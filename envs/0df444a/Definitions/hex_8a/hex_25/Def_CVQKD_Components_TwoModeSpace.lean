-- Prove2me | Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
-- name    : CVQKD_Components_TwoModeSpace
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:47.405336+00:00
-- url     : https://prove2.me/theorems/8a254217-3ec1-5f68-821c-9d23a491438d
-- title:
--   CVQKD definitions for Components / TwoModeSpace
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.TwoModeSpace` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Concrete full two-mode occupation coordinates. The two local Weyl displacements are transported through an explicit completed occupation regrouping; no finite photon projection or tensor-category abstraction is used. Specifically, it provides `twoModeAmplitude`, `twoModeAmplitude_eq`, `twoModeAmplitude_norm_sq`, `twoModeAmplitude_one`, `twoModeAmplitude_zero`, `twoModeBasis`, `twoModeBasis_eq_ket`, `twoModeBasis_inner`, `twoModeBasis_norm`, `twoModeCoherent`, and 12 further auxiliary declarations (22 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.TwoModeSpace` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/TwoModeSpace.lean#L13-L165

import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_20.hex_18.Def_CVQKD_Components_OneCopyTensor
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals

/-! Concrete full two-mode occupation coordinates. The two local Weyl
displacements are transported through an explicit completed occupation
regrouping; no finite photon projection or tensor-category abstraction is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne

def twoModeAmplitude (u : ℂ × ℂ) : Amplitudes (ABModes 1) :=
  packOneCopyAB (oneModeAmplitude u.1) (oneModeAmplitude u.2)

@[simp] theorem twoModeAmplitude_zero (u : ℂ × ℂ) : twoModeAmplitude u (0,0) = u.1 := rfl
@[simp] theorem twoModeAmplitude_one (u : ℂ × ℂ) : twoModeAmplitude u (0,1) = u.2 := rfl

theorem twoModeAmplitude_eq (α : Amplitudes (ABModes 1)) :
    twoModeAmplitude (α (0,0), α (0,1)) = α := by
  apply PiLp.ext
  rintro ⟨i,j⟩
  have hi : i = 0 := Fin.eq_zero i
  subst i
  fin_cases j <;> rfl

theorem twoModeAmplitude_norm_sq (u : ℂ × ℂ) :
    ‖twoModeAmplitude u‖ ^ 2 = ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 := oneCopyAB_norm_sq _

def twoModeCoherent (u : ℂ × ℂ) : Space (ABModes 1) := opticalCoherent (twoModeAmplitude u)

def twoOccupation : (ℕ × ℕ) ≃ Occupation (ABModes 1) :=
  (Equiv.prodCongr oneOccupation oneOccupation).trans oneCopyOccupationPair

@[simp] theorem twoOccupation_zero (k : ℕ × ℕ) : twoOccupation k (0,0) = k.1 := by
  change oneOccupation k.1 0 = k.1
  exact oneOccupation_apply _

@[simp] theorem twoOccupation_one (k : ℕ × ℕ) : twoOccupation k (0,1) = k.2 := by
  change oneOccupation k.2 0 = k.2
  exact oneOccupation_apply _

def twoModeBasis : HilbertBasis (ℕ × ℕ) ℂ (Space (ABModes 1)) :=
  HilbertBasis.ofRepr (occupationReindex twoOccupation)

theorem twoModeBasis_eq_ket (k : ℕ × ℕ) : twoModeBasis k = occupationKet (twoOccupation k) := by
  apply ext_inner_right ℂ
  intro v
  rw [← twoModeBasis.repr_apply_apply, occupationKet_inner_vector]
  rfl

@[simp] theorem twoModeBasis_inner (j k : ℕ × ℕ) :
    inner ℂ (twoModeBasis j) (twoModeBasis k) = if j = k then 1 else 0 := by
  simp only [twoModeBasis_eq_ket, occupationKet_inner, twoOccupation.injective.eq_iff]

@[simp] theorem twoModeBasis_norm (k : ℕ × ℕ) : ‖twoModeBasis k‖ = 1 :=
  twoModeBasis.orthonormal.norm_eq_one k

def twoModeTensor : Space (ABModes 1) ≃ₗᵢ[ℂ]
    EveSpace (Occupation (Fin 1)) (Space (Fin 1)) :=
  (occupationReindex oneCopyOccupationPair).trans
    (eveBasis (occupationBasis (ι := Occupation (Fin 1)))).repr.symm

@[simp] theorem twoModeTensor_apply (v : Space (ABModes 1))
    (a b : Occupation (Fin 1)) :
    twoModeTensor v a b = v (oneCopyOccupationPair (a,b)) := by
  have h := congrArg (fun w : lp (fun _ : Occupation (Fin 1) × Occupation (Fin 1) => ℂ) 2 =>
      w (a,b))
    ((eveBasis (occupationBasis (ι := Occupation (Fin 1)))).repr.apply_symm_apply
      (occupationReindex oneCopyOccupationPair v))
  simp only [eveBasis_repr, occupationReindex_apply] at h
  change inner ℂ (occupationBasis (ι := Occupation (Fin 1)) b) (twoModeTensor v a) =
    v (oneCopyOccupationPair (a,b)) at h
  have he (w : Space (Fin 1)) :
      inner ℂ (occupationBasis (ι := Occupation (Fin 1)) b) w = w b :=
    (occupationBasis (ι := Occupation (Fin 1))).repr_apply_apply _ _ |>.symm
  simpa only [he] using h

theorem twoModeTensor_coherent (u : ℂ × ℂ) :
    twoModeTensor (twoModeCoherent u) = eveProduct (oneModeCoherent u.1) (oneModeCoherent u.2) := by
  apply lp.ext
  funext a
  apply lp.ext
  funext b
  simp only [twoModeCoherent, twoModeAmplitude, twoModeTensor_apply, opticalCoherent_apply,
    opticalCoeff_packOneCopyAB, eveProduct_apply, oneModeCoherent,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

theorem twoModeCoherent_inner (u v : ℂ × ℂ) :
    inner ℂ (twoModeCoherent u) (twoModeCoherent v) =
      Complex.exp (-((‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 + ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 : ℝ) : ℂ) / 2 +
        conj u.1 * v.1 + conj u.2 * v.2) := by
  rw [← twoModeTensor.inner_map_map, twoModeTensor_coherent, twoModeTensor_coherent,
    eveProduct_inner, oneModeCoherent_inner, oneModeCoherent_inner, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem twoModeSwap_product (x y : Space (Fin 1)) :
    pureTensorSwap (eveProduct x y) = eveProduct y x := by
  apply lp.ext
  funext a
  apply lp.ext
  funext b
  simp only [pureTensorSwap_apply, eveProduct_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem twoModeSwap_symm_product (x y : Space (Fin 1)) :
    pureTensorSwap.symm (eveProduct x y) = eveProduct y x := by
  apply pureTensorSwap.injective
  rw [LinearIsometryEquiv.apply_symm_apply, twoModeSwap_product]

def twoModeDisplacement (m : ℂ × ℂ) : Space (ABModes 1) ≃ₗᵢ[ℂ] Space (ABModes 1) :=
  twoModeTensor.trans ((eveUnitary (displacement m.1)).trans
    (pureTensorSwap.trans ((eveUnitary (displacement m.2)).trans
      (pureTensorSwap.symm.trans twoModeTensor.symm))))

theorem twoModeDisplacement_coherent (m u : ℂ × ℂ) :
    twoModeDisplacement m (twoModeCoherent u) =
      (weylPhase m.1 u.1 * weylPhase m.2 u.2) • twoModeCoherent (u.1 + m.1, u.2 + m.2) := by
  apply twoModeTensor.injective
  simp only [twoModeDisplacement, LinearIsometryEquiv.trans_apply,
    twoModeTensor_coherent, eveUnitary_product, displacement_coherent]
  have hleft (c : ℂ) (x y : Space (Fin 1)) : eveProduct (c • x) y = c • eveProduct x y := by
    apply lp.ext
    funext i
    simp only [eveProduct_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
  simp only [map_smul, twoModeSwap_product, eveUnitary_product,
    displacement_coherent, hleft, twoModeSwap_symm_product,
    LinearIsometryEquiv.apply_symm_apply, twoModeTensor_coherent, smul_smul]

theorem twoModeDisplacement_symm_coherent (m u : ℂ × ℂ) :
    (twoModeDisplacement m).symm (twoModeCoherent u) =
      (weylPhase (-m.1) u.1 * weylPhase (-m.2) u.2) •
        twoModeCoherent (u.1 - m.1, u.2 - m.2) := by
  apply (twoModeDisplacement m).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, twoModeDisplacement_coherent, smul_smul]
  have h₁ : weylPhase (-m.1) u.1 * weylPhase m.1 (u.1 - m.1) = 1 := by
    simpa only [neg_neg, sub_eq_add_neg] using weylPhase_neg_cancel (-m.1) u.1
  have h₂ : weylPhase (-m.2) u.2 * weylPhase m.2 (u.2 - m.2) = 1 := by
    simpa only [neg_neg, sub_eq_add_neg] using weylPhase_neg_cancel (-m.2) u.2
  have h : (weylPhase (-m.1) u.1 * weylPhase (-m.2) u.2) *
      (weylPhase m.1 (u.1 - m.1) * weylPhase m.2 (u.2 - m.2)) = 1 := by
    calc
      _ = (weylPhase (-m.1) u.1 * weylPhase m.1 (u.1 - m.1)) *
        (weylPhase (-m.2) u.2 * weylPhase m.2 (u.2 - m.2)) := by ring
      _ = 1 := by rw [h₁, h₂, one_mul]
  rw [h, one_smul]
  simp only [sub_add_cancel]

end CVQKD.Components


