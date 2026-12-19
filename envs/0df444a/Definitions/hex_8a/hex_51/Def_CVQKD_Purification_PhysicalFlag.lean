-- Prove2me | Definitions.hex_8a.hex_51.Def_CVQKD_Purification_PhysicalFlag
-- name    : CVQKD_Purification_PhysicalFlag
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:23:57.979035+00:00
-- url     : https://prove2.me/theorems/8a51179b-f463-5520-908b-4ec20d98532e
-- title:
--   CVQKD definitions for Purification / PhysicalFlag
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.PhysicalFlag` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `eveOutputIsometry`, `eveOutputIsometry_apply`, `eveOutputLinear`, `eveOutput_include`, `flagInsertIsometry`, `fullTag`, `fullTag_include`, `physicalFlagged`, `physicalFlagged_eq_include` (9 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.PhysicalFlag` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/PhysicalFlag.lean#L13-L78

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_a5.hex_a6.Def_CVQKD_Purification_EveIntertwiner
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_c9.hex_36.Def_CVQKD_Purification_Flagged
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_3e.hex_4c.Def_CVQKD_TraceClass_LocalAction
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.TraceClass ContinuousLinearMap
variable {ι E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def eveOutputLinear (A : E →ₗᵢ[ℂ] F) : EveSpace ι E →ₗ[ℂ] EveSpace ι F where
  toFun x := ⟨fun i => A (x i), by
    apply memℓp_gen
    have h : Summable (fun i => ‖x i‖ ^ 2) := by
      simpa using (lp.memℓp x).summable (by norm_num)
    simpa using h⟩
  map_add' x y := by apply lp.ext; funext i; exact map_add A _ _
  map_smul' c x := by apply lp.ext; funext i; exact map_smul A _ _

def eveOutputIsometry (A : E →ₗᵢ[ℂ] F) : EveSpace ι E →ₗᵢ[ℂ] EveSpace ι F :=
  (eveOutputLinear A).isometryOfInner (fun x y => by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum x y]
    apply tsum_congr
    intro i
    exact A.inner_map_map _ _)

omit [CompleteSpace E] [CompleteSpace F] in
@[simp] theorem eveOutputIsometry_apply (A : E →ₗᵢ[ℂ] F) (x : EveSpace ι E) (i : ι) :
    eveOutputIsometry A x i = A (x i) := rfl

def flagInsertIsometry {J : Type*} [Fintype J] (j : J) : E →ₗᵢ[ℂ] Blocks J E :=
  (TraceClass.insert j).toLinearMap.isometryOfInner (fun e f => by
    classical
    simp [insert_apply])

def fullTag {J : Type*} [Fintype J] (j : J) : TC (EveSpace ι E) →ₗ[ℂ] TC (EveSpace ι (Blocks J E)) :=
  crossMap (eveOutputIsometry (flagInsertIsometry j)).toContinuousLinearMap
    (eveOutputIsometry (flagInsertIsometry j)).toContinuousLinearMap

omit [CompleteSpace E] [CompleteSpace F] in
theorem eveOutput_include {M : Type*} [Fintype M] [DecidableEq M] (K : ℕ) (A : E →ₗᵢ[ℂ] F) :
    (eveOutputIsometry A).toContinuousLinearMap ∘L
      (eveCutoffInclude (M := M) K).toContinuousLinearMap =
    (eveCutoffInclude (M := M) K).toContinuousLinearMap ∘L onOutput A.toContinuousLinearMap := by
  ext x d
  change A (eveCutoffInclude K x d) = eveCutoffInclude K (onOutput A.toContinuousLinearMap x) d
  rw [eveCutoffInclude_apply, eveCutoffInclude_apply]
  split_ifs <;> simp

theorem fullTag_include {M : Type*} [Fintype M] [DecidableEq M] (K : ℕ)
    {J : Type*} [Fintype J] (j : J) (rho : TC (Blocks (CutoffIndex M K) E)) :
    fullTag j (includeEve K rho) = includeEve K (tag j rho) := by
  simp only [fullTag, includeEve, tag, crossMap_comp, eveOutput_include]
  rfl

/-- The actual physical flagged state, using full W_U tensor I_E and definite
output flags, with the same ensemble fixed before the attack. -/
def physicalFlagged (n K : ℕ) (rho : TC (EveSpace (Occupation (ABModes n)) E)) :
    TC (EveSpace (Occupation (ABModes n)) (Blocks (Flag n K) E)) :=
  ∑ j : Flag n K, ((fixedEnsemble n K).weight j : ℂ) • fullTag j
    (crossMap (eveABAction n ((fixedEnsemble n K).unitary j)).toLinearIsometry.toContinuousLinearMap
      (eveABAction n ((fixedEnsemble n K).unitary j)).toLinearIsometry.toContinuousLinearMap rho)

/-- Exact whole-operator equality preserves every Eve/flag correlation. -/
theorem physicalFlagged_eq_include (n K : ℕ) (rho : TC (EveSpace (Occupation (ABModes n)) E))
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) :
    physicalFlagged n K rho = includeEve K (finiteFlagged n K (compressEve K rho)) := by
  conv_lhs => rw [← includeEve_compress K rho hs]
  simp only [physicalFlagged, finiteFlagged]
  rw [map_sum (includeEve (M := ABModes n) (E := Blocks (Flag n K) E) K)]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul (includeEve (M := ABModes n) (E := Blocks (Flag n K) E) K)]
  congr 1
  rw [eveABAction_include, fullTag_include]
  rfl

end CVQKD.Purification


