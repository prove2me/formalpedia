-- Prove2me | solution 1 for GlobalTheory.OrdLoc.SmoothPushforward.smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:03:32.88254+00:00
-- url     : https://prove2.me/submissions/2e1e8c0d-8618-4def-b873-9c23b535b94a

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_e0.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SaturatedOrdinaryIdealCutsOutCrystallineLocusStatement
import Definitions.hex_ef.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_UnramifiedLiftDeformation
import Definitions.hex_24.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CrLift
import Definitions.hex_6d.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SmoothCompl
import Definitions.hex_8d.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsTypeAndIsLocallyCrystallineRz
import Definitions.hex_fa.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PtCont
import Definitions.hex_ba.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_UnivEx
import Definitions.hex_b7.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_OrdinaryLocusIdealLeKerOfIsBasePoint
import Theorems.hex_e7.hex_e3.Thm_GlobalTheory_OrdLoc_SmoothPushforward_inDcr_push
import Theorems.hex_11.hex_84.Thm_GlobalTheory_OrdLoc_SmoothPushforward_push_inj
import Theorems.hex_d5.hex_30.Thm_GlobalTheory_OrdLoc_SmoothPushforward_exists_push
import Theorems.hex_60.hex_f8.Thm_GlobalTheory_OrdLoc_SmoothPushforward_le_ker
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_4f.hex_a8.Thm_UpperTheory_V_Loc_crLift
import Theorems.hex_f6.hex_90.Thm_UpperTheory_V_Loc_smoothCompl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.OrdLoc GlobalTheory.OrdLoc.SmoothPushforward
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ)
  (E : Type) [Field E] [Algebra ℚ_[l] E] [Module.Finite ℚ_[l] E] [Algebra O E] [Algebra ℤ_[l] E]
  [IsScalarTower ℤ_[l] O E] [IsScalarTower ℤ_[l] ℚ_[l] E]
  (x : U.R →ₐ[O] O) (hx : IsBase D.η D.Ψ U.r.hom x) (J : Ideal U.R)
  (hPC : GlobalTheory.OrdLoc.PtsCr D U J) (hCP : GlobalTheory.OrdLoc.CrPts D U J)
include hx hPC hCP
namespace GlobalTheory.OrdLoc.SmoothPushforward
theorem _root_.solution (hL : LocalPublishedTheorems) [IsFractionRing O E] :
    ∃ (n : ℕ) (P : Ideal U.R) (φ : U.R →ₐ[O] MvPowerSeries (Fin n) E), UpperTheory.V.Loc.IsCompl P x φ ∧ J ≤ P ∧
      (∃ y, x y ≠ 0 ∧ ∀ a ∈ P, y * a ∈ J) ∧ (∀ Q ∈ J.radical.minimalPrimes, Q ≤ RingHom.ker x ↔ Q = P) ∧
      P ∈ J.radical.minimalPrimes ∧ ringKrullDim (U.R ⧸ P) = (n + 1 : ℕ) := by
  refine smoothCompl (l := l) E U.R J x (le_ker D U E x hx J hCP) ?_
  intro B _ _ _ _ _ _ _ _ _ _ π hπ B' _ _ _ _ _ _ _ _ _ _ π' hπ' p hp hpπ f' hI hf'
  obtain ⟨r, hr, hrp⟩ := crLift hL D E B π hπ B' π' hπ' p hp hpπ _ (inDcr_push D U E x hx J hPC π' f' hf' hI)
  obtain ⟨f, hf, hfI, -⟩ := exists_push D U E x hx J hCP π hπ r hr
  refine ⟨f, hfI, fun a => ?_⟩
  have h := push_inj D U E x hx π' hπ' f' ((p.restrictScalars O).comp f) hf' (by
    rw [← hrp, ← hf]
    rfl)
  exact DFunLike.congr_fun h a
end GlobalTheory.OrdLoc.SmoothPushforward
