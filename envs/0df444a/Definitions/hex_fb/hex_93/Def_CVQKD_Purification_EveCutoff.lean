-- Prove2me | Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
-- name    : CVQKD_Purification_EveCutoff
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:34.262889+00:00
-- url     : https://prove2.me/theorems/fb939f97-6917-54be-9659-fe1c2e87ec4b
-- title:
--   CVQKD definitions for Purification / EveCutoff
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.EveCutoff` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `compressEve`, `compressEve_trace`, `eveCutoffCoordinates`, `eveCutoffCoordinates_apply`, `eveCutoffInclude`, `eveCutoffInclude_apply`, `eveCutoffLinear`, `eveCutoffLinear_apply`, `eveCutoffLinear_inner`, `evePhotonCutoff`, and 4 further auxiliary declarations (14 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.EveCutoff` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/EveCutoff.lean#L14-L120

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.TraceClass ContinuousLinearMap
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def eveCutoffLinear (K : ℕ) : Blocks (CutoffIndex M K) E →ₗ[ℂ] EveSpace (Occupation M) E where
  toFun x := ∑ a, lp.single 2 a.val (x a)
  map_add' x y := by simp [lp.single_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [lp.single_smul, Finset.smul_sum]

omit [CompleteSpace E] in
theorem eveCutoffLinear_apply (K : ℕ) (x : Blocks (CutoffIndex M K) E) (d : Occupation M) :
    eveCutoffLinear K x d = if h : d.degree ≤ K then x ⟨d,h⟩ else 0 := by
  simp only [eveCutoffLinear, LinearMap.coe_mk, AddHom.coe_mk, lp.coeFn_sum,
    Finset.sum_apply, lp.single_apply, Pi.single_apply]
  split_ifs with hd
  · rw [Finset.sum_eq_single (⟨d,hd⟩ : CutoffIndex M K)]
    · simp
    · intro a _ ha
      have hne : a.val ≠ d := fun h => ha (Subtype.ext h)
      simp [Ne.symm hne]
    · simp
  · apply Finset.sum_eq_zero
    intro a _
    have hne : a.val ≠ d := fun h => hd (h ▸ a.property)
    simp [Ne.symm hne]

omit [CompleteSpace E] in
theorem eveCutoffLinear_inner (K : ℕ) (x y : Blocks (CutoffIndex M K) E) :
    inner ℂ (eveCutoffLinear K x) (eveCutoffLinear K y) = inner ℂ x y := by
  change inner ℂ (∑ a, lp.single 2 a.val (x a)) (eveCutoffLinear K y) = _
  simp only [sum_inner, lp.inner_single_left, eveCutoffLinear_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [dif_pos a.property]

def eveCutoffInclude (K : ℕ) : Blocks (CutoffIndex M K) E →ₗᵢ[ℂ] EveSpace (Occupation M) E :=
  (eveCutoffLinear K).isometryOfInner (eveCutoffLinear_inner K)

omit [CompleteSpace E] in
theorem eveCutoffInclude_apply (K : ℕ) (x : Blocks (CutoffIndex M K) E) (d : Occupation M) :
    eveCutoffInclude K x d = if h : d.degree ≤ K then x ⟨d,h⟩ else 0 :=
  eveCutoffLinear_apply K x d

def eveCutoffCoordinates (K : ℕ) : EveSpace (Occupation M) E →L[ℂ] Blocks (CutoffIndex M K) E :=
  (eveCutoffInclude K).toContinuousLinearMap.adjoint

theorem eveCutoffCoordinates_apply (K : ℕ) (x : EveSpace (Occupation M) E) (a : CutoffIndex M K) :
    eveCutoffCoordinates K x a = x a.val := by
  apply ext_inner_left ℂ
  intro e
  have hinner := (insert_inner (F := E) a e (eveCutoffCoordinates K x)).symm
  rw [hinner]
  change inner ℂ (TraceClass.insert a e) ((eveCutoffInclude (M := M) (E := E) K).toContinuousLinearMap.adjoint x) = _
  rw [adjoint_inner_right]
  have hi : eveCutoffInclude K (TraceClass.insert a e) = lp.single 2 a.val e := by
    apply lp.ext
    funext d
    rw [eveCutoffInclude_apply, lp.single_apply, Pi.single_apply]
    by_cases he : d = a.val
    · subst d
      rw [dif_pos a.property]
      simp [insert_apply]
    · by_cases hd : d.degree ≤ K
      · rw [dif_pos hd]
        have hn : (⟨d,hd⟩ : CutoffIndex M K) ≠ a := fun h => he (congrArg Subtype.val h)
        simp [insert_apply, hn, he]
      · simp [hd, he]
  change inner ℂ (eveCutoffInclude K (TraceClass.insert a e)) x = _
  rw [hi, lp.inner_single_left]

def evePhotonCutoff (K : ℕ) : EveSpace (Occupation M) E →L[ℂ] EveSpace (Occupation M) E :=
  (eveCutoffInclude K).toContinuousLinearMap ∘L eveCutoffCoordinates K

theorem evePhotonCutoff_apply (K : ℕ) (x : EveSpace (Occupation M) E) (d : Occupation M) :
    evePhotonCutoff K x d = if d.degree ≤ K then x d else 0 := by
  change eveCutoffInclude K (eveCutoffCoordinates K x) d = _
  rw [eveCutoffInclude_apply]
  simp only [eveCutoffCoordinates_apply]
  split_ifs <;> rfl

def compressEve (K : ℕ) : TC (EveSpace (Occupation M) E) →ₗ[ℂ] TC (Blocks (CutoffIndex M K) E) :=
  crossMap (eveCutoffCoordinates K) (eveCutoffCoordinates K)

def includeEve (K : ℕ) : TC (Blocks (CutoffIndex M K) E) →ₗ[ℂ] TC (EveSpace (Occupation M) E) :=
  crossMap (eveCutoffInclude K).toContinuousLinearMap (eveCutoffInclude K).toContinuousLinearMap

theorem includeEve_compress (K : ℕ) (rho : TC (EveSpace (Occupation M) E))
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) : includeEve K (compressEve K rho) = rho := by
  rw [includeEve, compressEve, crossMap_comp]
  exact Subtype.ext hs

theorem includeEve_trace (K : ℕ) (rho : TC (Blocks (CutoffIndex M K) E)) :
    trace (includeEve K rho) = trace rho := trace_isometry _ _

theorem compressEve_trace (K : ℕ) (rho : TC (EveSpace (Occupation M) E))
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) : trace (compressEve K rho) = trace rho := by
  rw [← includeEve_trace K, includeEve_compress K rho hs]

end CVQKD.Purification


