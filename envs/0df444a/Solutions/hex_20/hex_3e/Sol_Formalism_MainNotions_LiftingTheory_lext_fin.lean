-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lext_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:17:46.716135+00:00
-- url     : https://prove2.me/submissions/04652d88-47de-4cc6-8c68-a8bd83be5f77

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable {V U V' : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    [AddCommGroup U] [Module LL U] [Module Qp U] [IsScalarTower Qp LL U]
    [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution [FiniteDimensional LL V] (ρ : Representation LL G V) (h : IsCrys PD ρ) :
    Module.Finite LL ↥(Dcris PD ρ) := by
  have := PD.finK₀
  by_cases h0 : Module.finrank LL V = 0
  · have hs : Subsingleton V := Module.finrank_zero_iff.1 h0
    have hs' : Subsingleton (V ⊗[Qp] B) := by
      refine ⟨fun a b => ?_⟩
      have hz : ∀ a : V ⊗[Qp] B, a = 0 := by
        intro a
        induction a using TensorProduct.induction_on with
        | zero => rfl
        | tmul x b => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
        | add a b ha hb => rw [ha, hb, add_zero]
      rw [hz a, hz b]
    infer_instance
  · apply Module.finite_of_finrank_pos
    unfold IsCrys at h
    rw [h]
    exact Nat.mul_pos Module.finrank_pos (Nat.pos_of_ne_zero h0)
end Formalism.MainNotions.LiftingTheory
