-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SplitSumStabLattice.mulVec_mem_hatL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:46:37.435886+00:00
-- url     : https://prove2.me/submissions/c4829095-dbec-44f9-860d-15f50dc3503d

import Mathlib
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitSumStabLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SplitSumStabLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.SplitSumStabLattice
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    {β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} {Λ : Submodule (𝓞 E) (Fin n → E)} (hβ : Formalism.L2.DIV.IsFrame β Λ)
    {k : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} (hk : k ∈ Formalism.L2.DIV.St β) {y : Fin n → E ⊗[F] Formalism.L2.Herm.Af F}
    (hy : y ∈ Formalism.L2.Herm.hatL (F := F) Λ) : k.val.mulVec y ∈ Formalism.L2.Herm.hatL (F := F) Λ := by
  obtain ⟨u, rfl⟩ := hk
  have hy' := (hβ y).1 hy
  refine (hβ _).2 fun i => ?_
  have e0 : β⁻¹ * Formalism.L2.DIV.frGL β u = Formalism.L2.DIV.intGL F E n u * β⁻¹ := by
    show β⁻¹ * (β * Formalism.L2.DIV.intGL F E n u * β⁻¹) = _
    group
  have e1 : (β⁻¹).val.mulVec ((Formalism.L2.DIV.frGL β u).val.mulVec y) =
      (Formalism.L2.DIV.intGL F E n u).val.mulVec ((β⁻¹).val.mulVec y) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, e0]
  rw [e1]
  show ∑ j, (Formalism.L2.DIV.intGL F E n u).val i j * ((β⁻¹).val.mulVec y) j ∈ _
  exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (u.val i j).2 (hy' j)
end GlobalTheory.IndefiniteRowSideFullHecke.SplitSumStabLattice
