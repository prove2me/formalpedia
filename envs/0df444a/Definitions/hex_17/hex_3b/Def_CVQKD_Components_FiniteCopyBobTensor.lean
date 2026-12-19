-- Prove2me | Definitions.hex_17.hex_3b.Def_CVQKD_Components_FiniteCopyBobTensor
-- name    : CVQKD_Components_FiniteCopyBobTensor
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:49.175706+00:00
-- url     : https://prove2.me/theorems/173b8533-3775-502b-be69-5d1b44532523
-- title:
--   CVQKD definitions for Components / FiniteCopyBobTensor
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.FiniteCopyBobTensor` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The actual finite-copy Bob/Alice/Eve regrouping and partial optical bra. All three occupation registers are full countable Hilbert spaces. Specifically, it provides `conjugateFiniteCopyOutcome`, `conjugateFiniteCopyOutcome_apply`, `finiteCopyBobSplit`, `finiteCopyBobSplit_apply`, `finiteCopyBobVector`, `finiteCopyModeEquiv`, `finiteCopyOccupationPair`, `opticalCoeff_packFiniteCopyAB`, `packFiniteCopyAB`, `packFiniteCopyAB_one`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.FiniteCopyBobTensor` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/FiniteCopyBobTensor.lean#L13-L114

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_b2.hex_02.Def_CVQKD_Components_OpticalRegrouping
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! The actual finite-copy Bob/Alice/Eve regrouping and partial optical bra.
All three occupation registers are full countable Hilbert spaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
namespace CVQKD.Components
variable (n : ℕ)
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

def finiteCopyModeEquiv : Fin n ⊕ Fin n ≃ ABModes n where
  toFun := Sum.elim (fun r => (r,0)) (fun r => (r,1))
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv p := by cases p <;> simp
  right_inv p := by rcases p with ⟨r,i⟩; fin_cases i <;> simp

def finiteCopyOccupationPair : Occupation (Fin n) × Occupation (Fin n) ≃ Occupation (ABModes n) :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm.trans (Finsupp.equivCongrLeft (finiteCopyModeEquiv n))

def packFiniteCopyAB (α β : Amplitudes (Fin n)) : Amplitudes (ABModes n) :=
  renameAmplitude (finiteCopyModeEquiv n) (sumAmplitude α β)

@[simp] theorem packFiniteCopyAB_zero (α β : Amplitudes (Fin n)) (r : Fin n) :
    packFiniteCopyAB n α β (r,0) = α r := rfl

@[simp] theorem packFiniteCopyAB_one (α β : Amplitudes (Fin n)) (r : Fin n) :
    packFiniteCopyAB n α β (r,1) = β r := rfl

theorem opticalCoeff_packFiniteCopyAB (α β : Amplitudes (Fin n))
    (a b : Occupation (Fin n)) :
    opticalCoeff (packFiniteCopyAB n α β) (finiteCopyOccupationPair n (a,b)) =
      opticalCoeff α a * opticalCoeff β b := by
  change opticalCoeff (renameAmplitude (finiteCopyModeEquiv n) (sumAmplitude α β))
    (Finsupp.equivMapDomain (finiteCopyModeEquiv n) (a.sumElim b)) = _
  rw [opticalCoeff_renameAmplitude, opticalCoeff_sumAmplitude]

def conjugateFiniteCopyOutcome (y : Outcome n) : Amplitudes (Fin n) :=
  WithLp.toLp 2 (fun r => conj (y r))

@[simp] theorem conjugateFiniteCopyOutcome_apply (y : Outcome n) (r : Fin n) :
    conjugateFiniteCopyOutcome n y r = conj (y r) := rfl

theorem recordAmplitude_eq_pack (x y : Outcome n) :
    recordAmplitude n x y = packFiniteCopyAB n x (conjugateFiniteCopyOutcome n y) := by
  apply PiLp.ext
  rintro ⟨r,i⟩
  fin_cases i <;> rfl

 def bobSplitIndex_FiniteCopyBobTensor :
    Occupation (Fin n) × (Occupation (Fin n) × Occupation (ABModes n)) ≃
      Occupation (ABModes n) × Occupation (ABModes n) where
  toFun p := (finiteCopyOccupationPair n (p.2.1,p.1),p.2.2)
  invFun p := (((finiteCopyOccupationPair n).symm p.1).2, (((finiteCopyOccupationPair n).symm p.1).1,p.2))
  left_inv p := by simp
  right_inv p := by simp

def finiteCopyBobSplit :
    EveSpace (Occupation (ABModes n)) (CanonicalCopy n) ≃ₗᵢ[ℂ]
      EveSpace (Occupation (Fin n)) (EveSpace (Occupation (Fin n)) (CanonicalCopy n)) :=
  (eveBasis (occupationBasis (ι := Occupation (ABModes n)))).repr.trans
    ((occupationReindex (bobSplitIndex_FiniteCopyBobTensor n)).trans
      (eveBasis (eveBasis (occupationBasis (ι := Occupation (ABModes n))))).repr.symm)

@[simp] theorem finiteCopyBobSplit_apply
    (ψ : EveSpace (Occupation (ABModes n)) (CanonicalCopy n))
    (a b : Occupation (Fin n)) (e : Occupation (ABModes n)) :
    finiteCopyBobSplit n ψ b a e = ψ (finiteCopyOccupationPair n (a,b)) e := by
  have h := congrArg (fun w : lp
      (fun _ : Occupation (Fin n) × (Occupation (Fin n) × Occupation (ABModes n)) => ℂ) 2 =>
        w (b,(a,e)))
    ((eveBasis (eveBasis (occupationBasis (ι := Occupation (ABModes n))))).repr.apply_symm_apply
      (occupationReindex (bobSplitIndex_FiniteCopyBobTensor n)
        ((eveBasis (occupationBasis (ι := Occupation (ABModes n)))).repr ψ)))
  simp only [eveBasis_repr, occupationReindex_apply] at h
  change _ = (eveBasis (occupationBasis (ι := Occupation (ABModes n)))).repr ψ
    (finiteCopyOccupationPair n (a,b),e) at h
  rw [eveBasis_repr] at h
  simp only [eveBasis_apply, lp.inner_single_left] at h
  change inner ℂ (occupationBasis (ι := Occupation (ABModes n)) e) (finiteCopyBobSplit n ψ b a) =
    inner ℂ (occupationBasis (ι := Occupation (ABModes n)) e)
      (ψ (finiteCopyOccupationPair n (a,b))) at h
  have he (v : CanonicalCopy n) : inner ℂ (occupationBasis (ι := Occupation (ABModes n)) e) v = v e :=
    (occupationBasis (ι := Occupation (ABModes n))).repr_apply_apply _ _ |>.symm
  simpa only [he] using h

/-- The actual unnormalized Alice/Eve vector after Bob alone, at physical
amplitude conjugate(y). The subsequent normalization is proved separately. -/
def finiteCopyBobVector (Λ : ParameterMatrix) (y : Outcome n) :
    EveSpace (Occupation (Fin n)) (CanonicalCopy n) :=
  eveBra (opticalCoherent (conjugateFiniteCopyOutcome n y)) (finiteCopyBobSplit n (componentVector n Λ))

end CVQKD.Components


