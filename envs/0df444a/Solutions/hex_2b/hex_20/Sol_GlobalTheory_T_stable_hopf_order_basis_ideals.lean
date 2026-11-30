-- Prove2me | solution 1 for GlobalTheory.T.stable_hopf_order_basis_ideals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:27:28.987136+00:00
-- url     : https://prove2.me/submissions/1124aadf-1b39-4f37-a2b3-13d96dafaa2b

import Mathlib
import Definitions.hex_b5.hex_96.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderBasisIdeals
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_84.hex_83.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StableHopfOrderBasisIdealsStatement
import Theorems.hex_a4.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_GR_flag_colen
import Theorems.hex_db.hex_eb.Thm_PositivityTheory_HtPt_Rc_flag_colen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → ∀ (N : Type) [AddCommGroup N] [Module F N] [Fintype N] [DecidableEq N] (AA : HopfOrder (C := C) R N), FStable F AA.carrier → ∀ (n : ℕ) (b : Module.Basis (Fin n) F N), ∀ (cs : Fin n → NNReal) (cN : NNReal), (∀ i : Fin n, HasColen R v (stepOrder AA.carrier (flagSub b i) (b i)) (cs i)) → HasColen R v AA.carrier cN → cN ^ (p ^ f) = (∏ i, cs i) ^ Fintype.card N := by
  first | exact @GlobalTheory.CompanionTheory.Ar.GR.flag_colen | exact GlobalTheory.CompanionTheory.Ar.GR.flag_colen | (intros; apply GlobalTheory.CompanionTheory.Ar.GR.flag_colen <;> assumption)
end _root_.GlobalTheory.T
