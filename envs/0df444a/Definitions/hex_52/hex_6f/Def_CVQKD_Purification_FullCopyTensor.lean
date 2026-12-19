-- Prove2me | Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
-- name    : CVQKD_Purification_FullCopyTensor
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:44.709467+00:00
-- url     : https://prove2.me/theorems/526ff41a-2ece-51d7-98ca-18fd8c801887
-- title:
--   CVQKD definitions for Purification / FullCopyTensor
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.FullCopyTensor` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Full, untruncated identification of the four-species physical Fock space with AB tensor its canonical copy. This interface preserves every occupation coefficient and is distinct from the earlier two-cutoff wrapper. Specifically, it provides `eveBasis`, `eveBasisFamily_orthogonal_eq_bot`, `eveBasisFamily_orthonormal`, `eveBasis_apply`, `eveBasis_repr`, `pairedOccupationEquiv`, `pairedOccupationEquiv_apply`, `physicalEveEquiv`, `physicalEveEquiv_apply`, `physicalToEve`, and 1 further auxiliary declarations (11 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.FullCopyTensor` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/FullCopyTensor.lean#L15-L107

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_68.hex_e4.Def_CVQKD_Purification_SeparableTensor
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! Full, untruncated identification of the four-species physical Fock
space with AB tensor its canonical copy. This interface preserves every
occupation coefficient and is distinct from the earlier two-cutoff wrapper. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexConjugate
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution CVQKD.TraceClass
variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem eveBasisFamily_orthonormal (b : HilbertBasis κ ℂ E) :
    Orthonormal ℂ (fun q : ι × κ => lp.single (E := fun _ : ι => E) 2 q.1 (b q.2)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i, k⟩ ⟨j, l⟩
  rw [lp.inner_single_left]
  simp only [lp.single_apply, Pi.single_apply]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, Prod.mk.injEq, true_and]
    exact orthonormal_iff_ite.mp b.orthonormal k l
  · simp [hij]

omit [CompleteSpace E] in
theorem eveBasisFamily_orthogonal_eq_bot (b : HilbertBasis κ ℂ E) :
    (Submodule.span ℂ (Set.range (fun q : ι × κ =>
      lp.single (E := fun _ : ι => E) 2 q.1 (b q.2))))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro v hv
  rw [Submodule.mem_bot]
  apply lp.ext
  funext i
  apply b.repr.injective
  ext k
  simp only [HilbertBasis.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply, inner_zero_right]
  have h := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (show lp.single (E := fun _ : ι => E) 2 i (b k) ∈
      Set.range (fun q : ι × κ => lp.single (E := fun _ : ι => E) 2 q.1 (b q.2))
        from ⟨(i,k), rfl⟩)) hv
  simpa only [lp.inner_single_left] using h

def eveBasis (b : HilbertBasis κ ℂ E) : HilbertBasis (ι × κ) ℂ (EveSpace ι E) :=
  HilbertBasis.mkOfOrthogonalEqBot (eveBasisFamily_orthonormal b) (eveBasisFamily_orthogonal_eq_bot b)

@[simp] theorem eveBasis_apply (b : HilbertBasis κ ℂ E) (q : ι × κ) :
    eveBasis b q = lp.single (E := fun _ : ι => E) 2 q.1 (b q.2) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) q

@[simp] theorem eveBasis_repr (b : HilbertBasis κ ℂ E) (v : EveSpace ι E) (i : ι) (k : κ) :
    (eveBasis b).repr v (i,k) = inner ℂ (b k) (v i) := by
  rw [HilbertBasis.repr_apply_apply, eveBasis_apply, lp.inner_single_left]

def pairedOccupationEquiv (n : ℕ) :
    Occupation (ABModes n) × Occupation (ABModes n) ≃ Occupation (PhysicalModes n) :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm.trans
    (Finsupp.equivCongrLeft (regroupABCopy n).symm)

@[simp] theorem pairedOccupationEquiv_apply (n : ℕ) (d e : Occupation (ABModes n)) :
    pairedOccupationEquiv n (d,e) = pairedOccupation n d e := rfl

/-- A genuine isometric equivalence on the entire physical Fock space. -/
def physicalEveEquiv (n : ℕ) : PhysicalSpace n ≃ₗᵢ[ℂ]
    EveSpace (Occupation (ABModes n)) (Space (ABModes n)) :=
  (occupationReindex (pairedOccupationEquiv n)).trans
    (eveBasis (occupationBasis (ι := Occupation (ABModes n)))).repr.symm

@[simp] theorem physicalEveEquiv_apply (n : ℕ) (v : PhysicalSpace n)
    (d e : Occupation (ABModes n)) :
    physicalEveEquiv n v d e = v (pairedOccupation n d e) := by
  have h := congrArg (fun w : lp (fun _ : Occupation (ABModes n) ×
      Occupation (ABModes n) => ℂ) 2 => w (d,e))
    ((eveBasis (occupationBasis (ι := Occupation (ABModes n)))).repr.apply_symm_apply
      (occupationReindex (pairedOccupationEquiv n) v))
  simp only [eveBasis_repr, occupationReindex_apply, pairedOccupationEquiv_apply] at h
  change inner ℂ (occupationBasis (ι := Occupation (ABModes n)) e)
      (physicalEveEquiv n v d) = v (pairedOccupation n d e) at h
  have he : inner ℂ (occupationBasis (ι := Occupation (ABModes n)) e)
      (physicalEveEquiv n v d) = physicalEveEquiv n v d e := by
    exact (occupationBasis (ι := Occupation (ABModes n))).repr_apply_apply _ _ |>.symm
  exact he.symm.trans h

def physicalToEve (n : ℕ) : HermitianTC (PhysicalSpace n) →L[ℝ]
    HermitianTC (EveSpace (Occupation (ABModes n)) (Space (ABModes n))) :=
  HermitianTC.sandwichCLM (physicalEveEquiv n).toLinearIsometry.toContinuousLinearMap

theorem physicalToEve_positive (n : ℕ) {T : HermitianTC (PhysicalSpace n)}
    (hT : HermitianTC.Positive T) : HermitianTC.Positive (physicalToEve n T) :=
  HermitianTC.sandwichMap_positive _ hT

end CVQKD.Purification


