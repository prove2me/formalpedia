-- Prove2me | solution 1 for GlobalTheory.DetInv.PartShift.toLin_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:55:56.979269+00:00
-- url     : https://prove2.me/submissions/e8ab5f59-cfb2-4186-acbd-3d352fd6487a

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_ba.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfInverse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.PartShift
variable {O : Type} [CommRing O] (C : Type) [Field C] [Algebra O C]
  {Γ Λ : Type} [CommRing Γ] [CommRing Λ] {h h' : ℕ}
  {ρ : Γ → Matrix (Fin h) (Fin h) O} {ρ' : Λ → Matrix (Fin h') (Fin h') O}
  {π : Γ →+* Λ} {e : Γ} {P : Matrix (Fin h') (Fin h) O} {I : Matrix (Fin h) (Fin h') O}
namespace GlobalTheory.DetInv.PartShift
theorem _root_.solution {m n : ℕ} (X : Matrix (Fin m) (Fin n) O) (t : Fin n → O) :
    Matrix.toLin' (X.map (algebraMap O C)) (incl C n t) = incl C m (X *ᵥ t) := by
  funext i
  rw [Matrix.toLin'_apply]
  exact (RingHom.map_mulVec (algebraMap O C) X t i).symm
end GlobalTheory.DetInv.PartShift
