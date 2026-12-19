-- Prove2me | Definitions.hex_a5.hex_a6.Def_CVQKD_Purification_EveIntertwiner
-- name    : CVQKD_Purification_EveIntertwiner
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:01.06942+00:00
-- url     : https://prove2.me/theorems/a5a607b9-45a7-5de7-9942-ddf3a79edc3f
-- title:
--   CVQKD definitions for Purification / EveIntertwiner
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.EveIntertwiner` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `eveABAction_include`, `eveABAction_intertwines`, `eveCutoffInclude_insert`, `eveCutoffInclude_product`, `liftMatrix_product` (5 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.EveIntertwiner` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/EveIntertwiner.lean#L14-L74

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_d2.hex_56.Def_CVQKD_Purification_CutoffAction
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_91.hex_82.Def_CVQKD_TraceClass_FiniteTensor
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_3e.hex_4c.Def_CVQKD_TraceClass_LocalAction
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.TraceClass ContinuousLinearMap Matrix
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem eveCutoffInclude_product (K : ℕ) (x : EuclideanSpace ℂ (CutoffIndex M K)) (e : E) :
    eveCutoffInclude K (finiteProduct x e) = eveProduct (cutoffInclude M K x) e := by
  apply lp.ext
  funext d
  rw [eveCutoffInclude_apply, eveProduct_apply, cutoffInclude_apply]
  split_ifs <;> simp

theorem eveCutoffInclude_insert (K : ℕ) (b : CutoffIndex M K) (e : E) :
    eveCutoffInclude K (TraceClass.insert b e) = eveProduct (occupationKet b.val) e := by
  rw [← finiteProduct_basis, eveCutoffInclude_product, cutoffInclude_basis]

omit [CompleteSpace E] in
theorem liftMatrix_product {I : Type*} [Fintype I] (A : Matrix I I ℂ)
    (x : EuclideanSpace ℂ I) (e : E) :
    liftMatrix A (finiteProduct x e) = finiteProduct (A.toEuclideanLin x) e := by
  ext i
  simp [liftMatrix_apply, finiteProduct, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]

theorem eveABAction_intertwines (n K : ℕ) (U : ModeUnitary n) :
    (eveABAction (E := E) n U).toLinearIsometry.toContinuousLinearMap ∘L
      (eveCutoffInclude K).toContinuousLinearMap =
    (eveCutoffInclude K).toContinuousLinearMap ∘L liftMatrix (abCutoffRepresentation n K U).val := by
  apply ContinuousLinearMap.ext
  intro x
  have hb (b : ABIndex n K) (e : E) :
      eveABAction n U (eveCutoffInclude K (TraceClass.insert b e)) =
        eveCutoffInclude K (liftMatrix (abCutoffRepresentation n K U).val (TraceClass.insert b e)) := by
    rw [eveCutoffInclude_insert, eveABAction_product, ← finiteProduct_basis,
      liftMatrix_product, eveCutoffInclude_product]
    congr 1
    symm
    change cutoffInclude (ABModes n) K
      ((cutoffUnitary (ABModes n) K (abUnitary n U)).val.toEuclideanLin
        (EuclideanSpace.basisFun (ABIndex n K) ℂ b)) = _
    have hm : (cutoffUnitary (ABModes n) K (abUnitary n U)).val.toEuclideanLin
        (EuclideanSpace.basisFun (ABIndex n K) ℂ b) =
        cutoffActionLinear (ABModes n) K (abUnitary n U)
          (EuclideanSpace.basisFun (ABIndex n K) ℂ b) := by
      apply PiLp.ext
      intro a
      change ((cutoffUnitary (ABModes n) K (abUnitary n U)).val *ᵥ _) a = _
      exact congrFun (cutoffUnitary_mulVec (ABModes n) K (abUnitary n U) _) a 
    rw [hm, cutoffAction_intertwines, cutoffInclude_basis]
    rfl
  have hx := sum_insert_coord x
  conv_lhs => rw [← hx]
  conv_rhs => rw [← hx]
  simp only [map_sum]
  exact Finset.sum_congr rfl (fun b _ => hb b (x b))

/-- Equality of the complete side-information operators, not only marginals. -/
theorem eveABAction_include (n K : ℕ) (U : ModeUnitary n)
    (rho : TC (Blocks (ABIndex n K) E)) :
    crossMap (eveABAction n U).toLinearIsometry.toContinuousLinearMap (eveABAction n U).toLinearIsometry.toContinuousLinearMap
      (includeEve K rho) =
    includeEve K (localCross (abCutoffRepresentation n K U).val
      (abCutoffRepresentation n K U).val rho) := by
  rw [includeEve, crossMap_comp, eveABAction_intertwines,
    localCross, crossMap_comp]

end CVQKD.Purification


