-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.subquo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:36:52.588068+00:00
-- url     : https://prove2.me/submissions/d3d58523-46fd-4e23-a4f4-51ee2c6bda28

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_b8.hex_50.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RangeSubtypeEq
import Theorems.hex_ac.hex_b6.Thm_PositivityTheory_HtPt_Rc_invFun_eq
import Theorems.hex_94.hex_5a.Thm_PositivityTheory_HtPt_Rc_exists_res
import Theorems.hex_91.hex_96.Thm_PositivityTheory_HtPt_Rc_exists_quo
import Theorems.hex_bb.hex_92.Thm_PositivityTheory_HtPt_Rc_colen_ses
import Theorems.hex_7c.hex_75.Thm_PositivityTheory_HtPt_Rc_fstable_map
import Theorems.hex_ea.hex_6e.Thm_PositivityTheory_HtPt_Rc_fstable_comap
import Theorems.hex_de.hex_1c.Thm_PositivityTheory_HtPt_Rc_range_subtype_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
namespace PositivityTheory.HtPt.Rc
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p] (f : ℕ), Fintype.card F = p ^ f → ∀ (N : Type) [AddCommGroup N] [Module F N] [Fintype N] [DecidableEq N] (AA : HopfOrder (C := C) R N), FStable F AA.carrier → ∀ (K : Submodule F N) [Fintype K] [DecidableEq K] [Fintype (N ⧸ K)] [DecidableEq (N ⧸ K)], (∃ AK : HopfOrder (C := C) R K, AK.carrier = (AA.carrier.map (LinearMap.funLeft R C (Subtype.val : K → N))) ∧ FStable F AK.carrier) ∧ (∃ AQ : HopfOrder (C := C) R (N ⧸ K), AQ.carrier = (AA.carrier.comap (LinearMap.funLeft R C (K.mkQ : N → N ⧸ K))) ∧ FStable F AQ.carrier) ∧ invFun AA.carrier K.toAddSubgroup = (AA.carrier.comap (LinearMap.funLeft R C (K.mkQ : N → N ⧸ K))).map (LinearMap.funLeft R C (K.mkQ : N → N ⧸ K)) ∧ ∀ c cQ cK, HasColen R v AA.carrier c → HasColen R v (AA.carrier.comap (LinearMap.funLeft R C (K.mkQ : N → N ⧸ K))) cQ → HasColen R v (AA.carrier.map (LinearMap.funLeft R C (Subtype.val : K → N))) cK → c = cQ ^ Fintype.card K * cK ^ Fintype.card (N ⧸ K) := by
  intro p _ C _ _ _ v R _ _ hv _ F _ _ _ _ f _ N _ _ _ _ AA hAA K _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨AK, hAK⟩ := exists_res hv AA K.subtype.toAddMonoidHom Subtype.val_injective
    exact ⟨AK, hAK, hAK ▸ fstable_map _ hAA K.subtype⟩
  · obtain ⟨AQ, hAQ⟩ := exists_quo hv AA K.mkQ.toAddMonoidHom K.mkQ_surjective
    exact ⟨AQ, hAQ, hAQ ▸ fstable_comap _ hAA K.mkQ⟩
  · exact invFun_eq _ K.mkQ.toAddMonoidHom K.mkQ_surjective _ (fun x => by simp)
  · intro c cQ cK hc hQ hK
    exact colen_ses hv AA K.subtype.toAddMonoidHom Subtype.val_injective K.mkQ.toAddMonoidHom
      K.mkQ_surjective (range_subtype_eq K) c cQ cK hc hQ hK
end PositivityTheory.HtPt.Rc
