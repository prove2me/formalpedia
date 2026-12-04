-- Prove2me | solution 1 for UpperTheory.V.Loc.PstExact.exists_tail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:16:24.327044+00:00
-- url     : https://prove2.me/submissions/1e2fa5b5-a0ef-4a5b-977c-060bfbc93037

import Definitions.hex_57.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatches
import Definitions.hex_c8.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DpstRankLeDimension
import Definitions.hex_f9.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamRepresentationTensorComparison
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicHodgePropertiesConjInvariant
import Definitions.hex_30.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PstExact
import Theorems.hex_83.hex_44.Thm_GlobalTheory_Per_ExactMult_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.Pst
  GlobalTheory.WeilDeligne TensorProduct Module GlobalTheory.Pst.DpstMap GlobalTheory.Pst.DmapNonzero
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.PstExact
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}
namespace UpperTheory.V.Loc.PstExact
theorem _root_.solution (r : Γ →* GL (Fin (n + 1)) k) (hr : ∀ g i j, j < i → (r g).val i j = 0) :
    ∃ r' : Γ →* GL (Fin n) k, ∀ g (i j : Fin n), (r' g).val i j = (r g).val i.succ j.succ := by
  let f : Γ →* Matrix (Fin n) (Fin n) k :=
    { toFun := fun g => (r g).val.submatrix Fin.succ Fin.succ
      map_one' := by
        rw [map_one, Units.val_one, Matrix.submatrix_one _ (Fin.succ_injective n)]
      map_mul' := fun g g' => by
        ext i j
        rw [map_mul, Units.val_mul, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succ,
          hr g i.succ 0 (Fin.succ_pos i), zero_mul, zero_add]
        rfl }
  exact ⟨f.toHomUnits, fun _ _ _ => rfl⟩
end UpperTheory.V.Loc.PstExact
