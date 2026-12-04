-- Prove2me | solution 1 for GlobalTheory.HodgeTateGlobal.comp_phiPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:49:22.800669+00:00
-- url     : https://prove2.me/submissions/58129dcf-f9c9-458d-86f6-a96cfc9f919c

import Mathlib
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_2f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbCompEq
import Definitions.hex_23.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbeddingStatement
import Definitions.hex_98.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAevalOfWeighted
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_06.hex_7a.Thm_GlobalTheory_T_frobenius_power_embedding


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer
open Formalism.BasicNotions.DivX (md)
open GlobalTheory GlobalTheory.HodgeTateGlobal
variable {D : D7}
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.HodgeTateGlobal
theorem _root_.solution (hp : UnramE D p) (jc : KW p →+* ℂ) (τ : Emb D p) (g : D.R.GG)
    (h : jc.comp τ = D.host.emb g) (n : ℕ) : jc.comp (phiPow D n τ) = D.host.emb (g * frobG D p ^ n) := by
  induction n with
  | zero => rw [pow_zero, mul_one, ← h]; rfl
  | succ n ih =>
    have e : phiPow D (n + 1) τ = phiPow D 1 (phiPow D n τ) := by
      unfold phiPow
      rw [pow_succ', pow_one]; rfl
    have e2 : D.host.sigmaOf (g * frobG D p ^ n * frobG D p) =
        D.host.sigmaOf (g * frobG D p ^ n) * D.host.sigmaOf (frobG D p) :=
      map_mul (D.host.gal).symm _ _
    rw [e, GlobalTheory.T.frobenius_power_embedding D p hp, ← RingHom.comp_assoc, ih, pow_succ (frobG D p), ← mul_assoc]
    unfold Host.emb
    rw [e2]; rfl
end GlobalTheory.HodgeTateGlobal
