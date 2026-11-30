-- Prove2me | solution 1 for GlobalTheory.MonoGen.exists_adjoin_eq_top_padicInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:10:42.520845+00:00
-- url     : https://prove2.me/submissions/2d4b4fa2-39dc-4114-b99f-abd656e9a1ef

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_4c.hex_56.Def_Formalism_LocalToGlobal_ProjectiveLattices_AvMono
import Definitions.hex_a5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdjoinEqTopPadicInt
import Theorems.hex_57.hex_32.Thm_Formalism_L2_Pj_AvAlg_exists_adjoin_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.MonoGen
namespace GlobalTheory.MonoGen
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Λ : Type) [CommRing Λ] [IsDomain Λ]
    [IsDiscreteValuationRing Λ] [Algebra ℤ_[p] Λ] [Module.Finite ℤ_[p] Λ] [FaithfulSMul ℤ_[p] Λ],
    ∃ α : Λ, Algebra.adjoin ℤ_[p] {α} = ⊤ := by
  intro p _ Λ _ _ _ _ _ _
  have hinj : Function.Injective (algebraMap ℤ_[p] Λ) := FaithfulSMul.algebraMap_injective _ _
  haveI : Algebra.IsIntegral ℤ_[p] Λ := Algebra.IsIntegral.of_finite ℤ_[p] Λ
  haveI : IsLocalHom (algebraMap ℤ_[p] Λ) :=
    RingHom.IsIntegral.isLocalHom (Algebra.IsIntegral.isIntegral (R := ℤ_[p]) (A := Λ)) hinj
  haveI : Finite (IsLocalRing.ResidueField ℤ_[p]) :=
    Finite.of_equiv _ (PadicInt.residueField (p := p)).symm.toEquiv
  exact Formalism.L2.Pj.AvAlg.exists_adjoin_eq_top hinj
end GlobalTheory.MonoGen
