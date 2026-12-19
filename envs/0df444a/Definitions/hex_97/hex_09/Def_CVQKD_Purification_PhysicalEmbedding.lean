-- Prove2me | Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
-- name    : CVQKD_Purification_PhysicalEmbedding
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:19.352744+00:00
-- url     : https://prove2.me/theorems/9709ff5f-3458-594b-b9d3-4654906cf467
-- title:
--   CVQKD definitions for Purification / PhysicalEmbedding
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.PhysicalEmbedding` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `pairedOccupation`, `pairedOccupation_abDegree`, `pairedOccupation_copyDegree`, `pairedOccupation_injective`, `physicalEmbed`, `physicalEmbedLinear`, `physicalEmbedLinear_inner`, `physicalEmbed_eq_sum`, `physicalPairKet`, `physicalPairKet_inner` (10 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.PhysicalEmbedding` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/PhysicalEmbedding.lean#L11-L69

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_ef.hex_99.Def_CVQKD_Invariant_PhysicalInterfaces
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution

/-- Inverse of the existing physical regrouping: first AB, then its canonical
copy (A′,B′). This differs from the c/d bank decomposition. -/
def pairedOccupation (n : ℕ) (d e : Occupation (ABModes n)) : Occupation (PhysicalModes n) :=
  Finsupp.equivMapDomain (regroupABCopy n).symm (d.sumElim e)

theorem pairedOccupation_injective (n : ℕ) :
    Function.Injective (fun de : Occupation (ABModes n) × Occupation (ABModes n) =>
      pairedOccupation n de.1 de.2) := by
  intro de fg h
  apply (Finsupp.sumFinsuppEquivProdFinsupp.symm).injective
  exact (Finsupp.equivCongrLeft (regroupABCopy n).symm).injective h

theorem pairedOccupation_abDegree (n : ℕ) (d e : Occupation (ABModes n)) :
    abPhotonDegree (pairedOccupation n d e) = d.degree := by
  simp [abPhotonDegree, pairedOccupation, Finsupp.equivMapDomain_apply,
    regroupABCopy, Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem pairedOccupation_copyDegree (n : ℕ) (d e : Occupation (ABModes n)) :
    copyPhotonDegree (pairedOccupation n d e) = e.degree := by
  simp [copyPhotonDegree, pairedOccupation, Finsupp.equivMapDomain_apply,
    regroupABCopy, Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_two,
    add_comm]

def physicalPairKet (n K : ℕ) (ab : ABIndex n K × ABIndex n K) : PhysicalSpace n :=
  occupationKet (pairedOccupation n ab.1.val ab.2.val)

theorem physicalPairKet_inner (n K : ℕ) (ab cd : ABIndex n K × ABIndex n K) :
    inner ℂ (physicalPairKet n K ab) (physicalPairKet n K cd) = if ab = cd then 1 else 0 := by
  simp only [physicalPairKet, occupationKet_inner]
  congr 1
  apply propext
  constructor
  · intro h
    have hp : (ab.1.val, ab.2.val) = (cd.1.val, cd.2.val) := pairedOccupation_injective n h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
  · rintro rfl
    rfl

def physicalEmbedLinear (n K : ℕ) :
    EuclideanSpace ℂ (ABIndex n K × ABIndex n K) →ₗ[ℂ] PhysicalSpace n where
  toFun x := ∑ ab, x ab • physicalPairKet n K ab
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

theorem physicalEmbedLinear_inner (n K : ℕ)
    (x y : EuclideanSpace ℂ (ABIndex n K × ABIndex n K)) :
    inner ℂ (physicalEmbedLinear n K x) (physicalEmbedLinear n K y) = inner ℂ x y := by
  simp only [physicalEmbedLinear, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, physicalPairKet_inner, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, PiLp.inner_apply, RCLike.inner_apply]

/-- Actual isometric embedding into the unchanged four-species occupation space. -/
def physicalEmbed (n K : ℕ) :
    EuclideanSpace ℂ (ABIndex n K × ABIndex n K) →ₗᵢ[ℂ] PhysicalSpace n :=
  (physicalEmbedLinear n K).isometryOfInner (physicalEmbedLinear_inner n K)

theorem physicalEmbed_eq_sum (n K : ℕ)
    (x : EuclideanSpace ℂ (ABIndex n K × ABIndex n K)) :
    physicalEmbed n K x = ∑ ab, x ab • physicalPairKet n K ab := rfl

end CVQKD.Purification


