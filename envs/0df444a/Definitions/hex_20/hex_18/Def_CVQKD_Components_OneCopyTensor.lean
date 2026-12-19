-- Prove2me | Definitions.hex_20.hex_18.Def_CVQKD_Components_OneCopyTensor
-- name    : CVQKD_Components_OneCopyTensor
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:06.165285+00:00
-- url     : https://prove2.me/theorems/2018356f-d6d8-573e-a528-3496913b7b14
-- title:
--   CVQKD definitions for Components / OneCopyTensor
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.OneCopyTensor` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The actual one-copy Bob/Alice/Eve regrouping and partial optical bra. All three occupation registers are full countable Hilbert spaces. Specifically, it provides `conjugateOneCopyOutcome`, `conjugateOneCopyOutcome_apply`, `oneCopyBobSplit`, `oneCopyBobSplit_apply`, `oneCopyBobVector`, `oneCopyModeEquiv`, `oneCopyOccupationPair`, `opticalCoeff_packOneCopyAB`, `packOneCopyAB`, `packOneCopyAB_one`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.OneCopyTensor` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneCopyTensor.lean#L12-L113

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

/-! The actual one-copy Bob/Alice/Eve regrouping and partial optical bra.
All three occupation registers are full countable Hilbert spaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

def oneCopyModeEquiv : Fin 1 ⊕ Fin 1 ≃ ABModes 1 where
  toFun := Sum.elim (fun r => (r,0)) (fun r => (r,1))
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv p := by cases p <;> simp
  right_inv p := by rcases p with ⟨r,i⟩; fin_cases i <;> simp

def oneCopyOccupationPair : Occupation (Fin 1) × Occupation (Fin 1) ≃ Occupation (ABModes 1) :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm.trans (Finsupp.equivCongrLeft oneCopyModeEquiv)

def packOneCopyAB (α β : Amplitudes (Fin 1)) : Amplitudes (ABModes 1) :=
  renameAmplitude oneCopyModeEquiv (sumAmplitude α β)

@[simp] theorem packOneCopyAB_zero (α β : Amplitudes (Fin 1)) (r : Fin 1) :
    packOneCopyAB α β (r,0) = α r := rfl

@[simp] theorem packOneCopyAB_one (α β : Amplitudes (Fin 1)) (r : Fin 1) :
    packOneCopyAB α β (r,1) = β r := rfl

theorem opticalCoeff_packOneCopyAB (α β : Amplitudes (Fin 1))
    (a b : Occupation (Fin 1)) :
    opticalCoeff (packOneCopyAB α β) (oneCopyOccupationPair (a,b)) =
      opticalCoeff α a * opticalCoeff β b := by
  change opticalCoeff (renameAmplitude oneCopyModeEquiv (sumAmplitude α β))
    (Finsupp.equivMapDomain oneCopyModeEquiv (a.sumElim b)) = _
  rw [opticalCoeff_renameAmplitude, opticalCoeff_sumAmplitude]

def conjugateOneCopyOutcome (y : Outcome 1) : Amplitudes (Fin 1) :=
  WithLp.toLp 2 (fun r => conj (y r))

@[simp] theorem conjugateOneCopyOutcome_apply (y : Outcome 1) (r : Fin 1) :
    conjugateOneCopyOutcome y r = conj (y r) := rfl

theorem recordAmplitude_one_eq_pack (x y : Outcome 1) :
    recordAmplitude 1 x y = packOneCopyAB x (conjugateOneCopyOutcome y) := by
  apply PiLp.ext
  rintro ⟨r,i⟩
  fin_cases i <;> rfl

 def bobSplitIndex_OneCopyTensor :
    Occupation (Fin 1) × (Occupation (Fin 1) × Occupation (ABModes 1)) ≃
      Occupation (ABModes 1) × Occupation (ABModes 1) where
  toFun p := (oneCopyOccupationPair (p.2.1,p.1),p.2.2)
  invFun p := ((oneCopyOccupationPair.symm p.1).2, ((oneCopyOccupationPair.symm p.1).1,p.2))
  left_inv p := by simp
  right_inv p := by simp

def oneCopyBobSplit :
    EveSpace (Occupation (ABModes 1)) (CanonicalCopy 1) ≃ₗᵢ[ℂ]
      EveSpace (Occupation (Fin 1)) (EveSpace (Occupation (Fin 1)) (CanonicalCopy 1)) :=
  (eveBasis (occupationBasis (ι := Occupation (ABModes 1)))).repr.trans
    ((occupationReindex bobSplitIndex_OneCopyTensor).trans
      (eveBasis (eveBasis (occupationBasis (ι := Occupation (ABModes 1))))).repr.symm)

@[simp] theorem oneCopyBobSplit_apply
    (ψ : EveSpace (Occupation (ABModes 1)) (CanonicalCopy 1))
    (a b : Occupation (Fin 1)) (e : Occupation (ABModes 1)) :
    oneCopyBobSplit ψ b a e = ψ (oneCopyOccupationPair (a,b)) e := by
  have h := congrArg (fun w : lp
      (fun _ : Occupation (Fin 1) × (Occupation (Fin 1) × Occupation (ABModes 1)) => ℂ) 2 =>
        w (b,(a,e)))
    ((eveBasis (eveBasis (occupationBasis (ι := Occupation (ABModes 1))))).repr.apply_symm_apply
      (occupationReindex bobSplitIndex_OneCopyTensor
        ((eveBasis (occupationBasis (ι := Occupation (ABModes 1)))).repr ψ)))
  simp only [eveBasis_repr, occupationReindex_apply] at h
  change _ = (eveBasis (occupationBasis (ι := Occupation (ABModes 1)))).repr ψ
    (oneCopyOccupationPair (a,b),e) at h
  rw [eveBasis_repr] at h
  simp only [eveBasis_apply, lp.inner_single_left] at h
  change inner ℂ (occupationBasis (ι := Occupation (ABModes 1)) e) (oneCopyBobSplit ψ b a) =
    inner ℂ (occupationBasis (ι := Occupation (ABModes 1)) e)
      (ψ (oneCopyOccupationPair (a,b))) at h
  have he (v : CanonicalCopy 1) : inner ℂ (occupationBasis (ι := Occupation (ABModes 1)) e) v = v e :=
    (occupationBasis (ι := Occupation (ABModes 1))).repr_apply_apply _ _ |>.symm
  simpa only [he] using h

/-- The actual unnormalized Alice/Eve vector after Bob alone, at physical
amplitude conjugate(y). The subsequent normalization is proved separately. -/
def oneCopyBobVector (Λ : ParameterMatrix) (y : Outcome 1) :
    EveSpace (Occupation (Fin 1)) (CanonicalCopy 1) :=
  eveBra (opticalCoherent (conjugateOneCopyOutcome y)) (oneCopyBobSplit (componentVector 1 Λ))

end CVQKD.Components


