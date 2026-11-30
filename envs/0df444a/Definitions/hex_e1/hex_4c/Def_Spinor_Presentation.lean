-- Prove2me | Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
-- name    : Spinor_Presentation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T06:28:30.172341+00:00
-- url     : https://prove2.me/theorems/e14c6b13-4ecd-5087-b57b-34346e438625
-- title:
--   Presentation
-- statement:
--   Definitions and structural lemmas for Presentation, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Presentation.lean

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_13.hex_6c.Thm_Spinor_commute_of_spinIsometryRepresentation_eq_one
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_80.hex_39.Thm_Spinor_finrank_evenExterior
import Theorems.hex_c2.hex_f2.Thm_Spinor_finrank_evenWittExterior_of_hyperbolic
import Theorems.hex_74.hex_a3.Thm_Spinor_finrank_oddExterior
import Theorems.hex_9e.hex_b6.Thm_Spinor_finrank_oddWittExterior_of_hyperbolic
import Theorems.hex_26.hex_f5.Thm_Spinor_finrank_wittExteriorModel_of_hyperbolic
import Theorems.hex_2c.hex_5b.Thm_Spinor_hyperbolicClifford_eq_algebraMap_of_commute
import Theorems.hex_14.hex_dc.Thm_Spinor_hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
import Theorems.hex_5e.hex_2a.Thm_Spinor_negativeChiral_zero_eq_oddExteriorSubmodule
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_1b.hex_34.Thm_Spinor_positiveChiral_zero_eq_evenExteriorSubmodule
import Theorems.hex_d3.hex_86.Thm_Spinor_spinIsometryRepresentation_eq_one_iff_coe_eq_one_or_neg_one_of_kernel_scalars
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_c0.hex_70.Thm_Spinor_spinRepresentation_apply_of_coe_eq_algebraMap
import Theorems.hex_d2.hex_58.Thm_Spinor_spinRepresentation_eq_algebraMap_of_coe_eq_algebraMap
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
import Theorems.hex_7e.hex_19.Thm_Spinor_spinRepresentation_mem_negativeChiral
import Theorems.hex_81.hex_47.Thm_Spinor_spinRepresentation_mem_positiveChiral
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff


set_option autoImplicit false
namespace Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
section ModuleEndProjectiveHelpers
variable {M : Type*} [AddCommGroup M] [Module K M]
theorem submodule_map_mul_end_eq (L : Submodule K M) (f g : Module.End K M) :
    L.map (f * g) = (L.map g).map f := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨g x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
theorem submodule_map_one_eq (L : Submodule K M) :
    L.map (1 : Module.End K M) = L := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hy
    exact ⟨y, hy, by simp⟩
theorem submodule_map_algebraMap_neg_one_eq (L : Submodule K M) :
    L.map (algebraMap K (Module.End K M) (-1)) = L := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [Algebra.smul_def] using L.neg_mem hx
  · intro hy
    exact ⟨-y, L.neg_mem hy, by simp⟩
end ModuleEndProjectiveHelpers
structure HyperbolicPresentation (Q : QuadraticForm K V) where
  W : Submodule K V
  iso : Q.IsometryEquiv (QuadraticForm.dualProd K W)
namespace HyperbolicPresentation
variable {Q : QuadraticForm K V}
abbrev spinorModule (P : HyperbolicPresentation Q) :=
  IsotropicExteriorModel (K := K) P.W
noncomputable abbrev evenSpinorModule (P : HyperbolicPresentation Q) :=
  evenExteriorSubmodule (K := K) P.W
noncomputable abbrev oddSpinorModule (P : HyperbolicPresentation Q) :=
  oddExteriorSubmodule (K := K) P.W
def isotropicSubmodule (P : HyperbolicPresentation Q) : Submodule K V :=
  hyperbolicIsotropicSubmodule (K := K) (Q := Q) (W := P.W) P.iso
section FiniteDimensional
variable [FiniteDimensional K V]
section InvertibleTwo
variable [Invertible (2 : K)]
theorem finrank_evenSpinorModule (P : HyperbolicPresentation Q) (hW : 0 < Module.finrank K P.W) :
    Module.finrank K (P.evenSpinorModule) = 2 ^ (Module.finrank K P.W - 1) := by
  simpa [evenSpinorModule] using finrank_evenExterior (K := K) P.W hW
theorem finrank_oddSpinorModule (P : HyperbolicPresentation Q) (hW : 0 < Module.finrank K P.W) :
    Module.finrank K (P.oddSpinorModule) = 2 ^ (Module.finrank K P.W - 1) := by
  simpa [oddSpinorModule] using finrank_oddExterior (K := K) P.W hW
end InvertibleTwo
end FiniteDimensional
section InvertibleTwo
variable [Invertible (2 : K)]
noncomputable def cliffordAction (P : HyperbolicPresentation Q) :
    CliffordAlgebra Q →ₐ[K] Module.End K (P.spinorModule) :=
  hyperbolicCliffordAction (K := K) (Q := Q) (W := P.W) P.iso
abbrev cliffordModule (P : HyperbolicPresentation Q) :
    Module (CliffordAlgebra Q) (P.spinorModule) :=
  hyperbolicModule (K := K) (Q := Q) (W := P.W) P.iso
@[simp] theorem cliffordModule_smul (P : HyperbolicPresentation Q)
    (a : CliffordAlgebra Q) (x : P.spinorModule) :
    letI := P.cliffordModule
    a • x = P.cliffordAction a x := rfl
noncomputable def spinRepresentation (P : HyperbolicPresentation Q) :
    spinGroup Q →* Module.End K (P.spinorModule) :=
  hyperbolicSpinRepresentation (K := K) (Q := Q) (W := P.W) P.iso
abbrev spinMulAction (P : HyperbolicPresentation Q) :
    MulAction (spinGroup Q) (P.spinorModule) :=
  hyperbolicMulAction (K := K) (Q := Q) (W := P.W) P.iso
@[simp] theorem spinMulAction_smul (P : HyperbolicPresentation Q)
    (g : spinGroup Q) (x : P.spinorModule) :
    letI := P.spinMulAction
    g • x = P.spinRepresentation g x := rfl
@[simp] theorem cliffordAction_apply_ι (P : HyperbolicPresentation Q) (v : V)
    (x : P.spinorModule) :
    P.cliffordAction (CliffordAlgebra.ι Q v) x = splitGeneratorAction (K := K) P.W (P.iso v) x :=
  hyperbolicCliffordAction_apply_ι (K := K) (Q := Q) (W := P.W) P.iso v x
@[simp] theorem cliffordAction_sq_apply (P : HyperbolicPresentation Q) (v : V) (x : P.spinorModule) :
    P.cliffordAction (CliffordAlgebra.ι Q v) (P.cliffordAction (CliffordAlgebra.ι Q v) x) =
      Q v • x :=
  hyperbolicCliffordAction_sq_apply (K := K) (Q := Q) (W := P.W) P.iso v x
theorem cliffordAction_injective [FiniteDimensional K V] (P : HyperbolicPresentation Q) :
    Function.Injective P.cliffordAction := by
  exact hyperbolicCliffordAction_injective (K := K) (Q := Q) (W := P.W) P.iso
noncomputable def cliffordEquivEnd [FiniteDimensional K V] (P : HyperbolicPresentation Q) :
    CliffordAlgebra Q ≃ₐ[K] Module.End K P.spinorModule :=
  hyperbolicCliffordEquivEnd (K := K) (Q := Q) (W := P.W) P.iso
@[simp] theorem cliffordEquivEnd_apply [FiniteDimensional K V] (P : HyperbolicPresentation Q)
    (a : CliffordAlgebra Q) :
    P.cliffordEquivEnd a = P.cliffordAction a := rfl
theorem spinIsometryRepresentation_eq_one_iff_coe_eq_one_or_neg_one [FiniteDimensional K V]
    (P : HyperbolicPresentation Q) (x : spinGroup Q) :
    spinIsometryRepresentation (Q := Q) x = 1 ↔
      (x : CliffordAlgebra Q) = 1 ∨ (x : CliffordAlgebra Q) = -1 := by
  refine spinIsometryRepresentation_eq_one_iff_coe_eq_one_or_neg_one_of_kernel_scalars
    (Q := Q) ?_ x
  intro y hy
  exact hyperbolicClifford_eq_algebraMap_of_commute (K := K) (Q := Q) (W := P.W) P.iso
    (a := (y : CliffordAlgebra Q))
    (hcomm := commute_of_spinIsometryRepresentation_eq_one (Q := Q) y hy)
@[simp] theorem spinRepresentation_apply (P : HyperbolicPresentation Q) (x : spinGroup Q) :
    P.spinRepresentation x = P.cliffordAction x := rfl
theorem spinRepresentation_injective [FiniteDimensional K V] (P : HyperbolicPresentation Q) :
    Function.Injective P.spinRepresentation := by
  intro x y hxy
  apply Subtype.ext
  apply P.cliffordAction_injective
  simpa [spinRepresentation_apply] using hxy
theorem spinRepresentation_eq_algebraMap_of_coe_eq_algebraMap (P : HyperbolicPresentation Q)
    (x : spinGroup Q) (r : K)
    (hx : (x : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) r) :
    P.spinRepresentation x = algebraMap K (Module.End K P.spinorModule) r := by
  rw [spinRepresentation_apply, hx]
  exact P.cliffordAction.commutes r
theorem spinRepresentation_apply_of_coe_eq_algebraMap (P : HyperbolicPresentation Q)
    (x : spinGroup Q) (r : K)
    (hx : (x : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) r)
    (v : P.spinorModule) :
    P.spinRepresentation x v = r • v := by
  simpa [Algebra.smul_def] using
    congrArg (fun f : Module.End K P.spinorModule => f v)
      (spinRepresentation_eq_algebraMap_of_coe_eq_algebraMap (K := K) (Q := Q) P x r hx)
theorem submodule_map_spinRepresentation_eq_self_of_spinIsometryRepresentation_eq_one
    [FiniteDimensional K V] (P : HyperbolicPresentation Q) (x : spinGroup Q)
    (hx : spinIsometryRepresentation (Q := Q) x = 1)
    (L : Submodule K P.spinorModule) :
    L.map (P.spinRepresentation x) = L := by
  rcases (P.spinIsometryRepresentation_eq_one_iff_coe_eq_one_or_neg_one x).mp hx with hx1 | hxneg
  · have hspin : P.spinRepresentation x = algebraMap K (Module.End K P.spinorModule) 1 :=
      P.spinRepresentation_eq_algebraMap_of_coe_eq_algebraMap x 1 (by simpa using hx1)
    rw [hspin]
    simpa using submodule_map_one_eq L
  · have hspin : P.spinRepresentation x = algebraMap K (Module.End K P.spinorModule) (-1) :=
      P.spinRepresentation_eq_algebraMap_of_coe_eq_algebraMap x (-1) (by simpa using hxneg)
    rw [hspin]
    exact submodule_map_algebraMap_neg_one_eq L
theorem submodule_map_spinRepresentation_eq_of_spinIsometryRepresentation_eq
    [FiniteDimensional K V] (P : HyperbolicPresentation Q) {x y : spinGroup Q}
    (hxy : spinIsometryRepresentation (Q := Q) x = spinIsometryRepresentation (Q := Q) y)
    (L : Submodule K P.spinorModule) :
    L.map (P.spinRepresentation x) = L.map (P.spinRepresentation y) := by
  have hker : spinIsometryRepresentation (Q := Q) (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, hxy, mul_inv_cancel]
  have hfix :
      (L.map (P.spinRepresentation y)).map (P.spinRepresentation (x * y⁻¹)) =
        L.map (P.spinRepresentation y) :=
    P.submodule_map_spinRepresentation_eq_self_of_spinIsometryRepresentation_eq_one
      (x * y⁻¹) hker (L.map (P.spinRepresentation y))
  have hx_decomp : x = (x * y⁻¹) * y := by
    simp
  have hprod :
      P.spinRepresentation x =
        P.spinRepresentation (x * y⁻¹) * P.spinRepresentation y := by
    calc
      P.spinRepresentation x = P.spinRepresentation ((x * y⁻¹) * y) :=
        congrArg P.spinRepresentation hx_decomp
      _ = P.spinRepresentation (x * y⁻¹) * P.spinRepresentation y :=
        map_mul P.spinRepresentation (x * y⁻¹) y
  calc
    L.map (P.spinRepresentation x)
        = L.map (P.spinRepresentation (x * y⁻¹) * P.spinRepresentation y) := by rw [hprod]
    _ = (L.map (P.spinRepresentation y)).map (P.spinRepresentation (x * y⁻¹)) := by
      exact submodule_map_mul_end_eq L (P.spinRepresentation (x * y⁻¹)) (P.spinRepresentation y)
    _ = L.map (P.spinRepresentation y) := hfix
noncomputable def spinIsometryImageSubmoduleAction [FiniteDimensional K V]
    (P : HyperbolicPresentation Q)
    (g : MonoidHom.range (spinIsometryRepresentation (Q := Q)))
    (L : Submodule K P.spinorModule) : Submodule K P.spinorModule :=
  L.map (P.spinRepresentation (Classical.choose g.property))
theorem spinIsometryImageSubmoduleAction_eq_map [FiniteDimensional K V]
    (P : HyperbolicPresentation Q)
    (g : MonoidHom.range (spinIsometryRepresentation (Q := Q)))
    (x : spinGroup Q) (hx : spinIsometryRepresentation (Q := Q) x = g)
    (L : Submodule K P.spinorModule) :
    P.spinIsometryImageSubmoduleAction g L = L.map (P.spinRepresentation x) := by
  have hchoose :
      spinIsometryRepresentation (Q := Q) (Classical.choose g.property) =
        spinIsometryRepresentation (Q := Q) x := by
    rw [Classical.choose_spec g.property, hx]
  exact P.submodule_map_spinRepresentation_eq_of_spinIsometryRepresentation_eq hchoose L
@[simp] theorem spinIsometryImageSubmoduleAction_one [FiniteDimensional K V]
    (P : HyperbolicPresentation Q) (L : Submodule K P.spinorModule) :
    P.spinIsometryImageSubmoduleAction 1 L = L := by
  rw [P.spinIsometryImageSubmoduleAction_eq_map 1 1
    ((spinIsometryRepresentation (Q := Q)).map_one) L]
  simpa using submodule_map_one_eq L
@[simp] theorem spinRepresentation_eq_one_iff [FiniteDimensional K V]
    (P : HyperbolicPresentation Q) (x : spinGroup Q) :
    P.spinRepresentation x = 1 ↔ x = 1 := by
  constructor
  · intro hx
    exact P.spinRepresentation_injective (by simpa using hx)
  · intro hx
    rw [hx]
    simp
noncomputable def cliffordEquivMatrix [FiniteDimensional K V] (P : HyperbolicPresentation Q) :
    CliffordAlgebra Q ≃ₐ[K]
      Matrix (Fin (Module.finrank K P.spinorModule)) (Fin (Module.finrank K P.spinorModule)) K :=
  let b := Module.finBasis K P.W
  letI : FiniteDimensional K P.spinorModule := b.ExteriorAlgebra.finiteDimensional_of_finite
  P.cliffordEquivEnd.trans (LinearMap.toMatrixAlgEquiv (Module.finBasis K P.spinorModule))
noncomputable def cliffordEquivMatrixOfFinrankEq [FiniteDimensional K V] (P : HyperbolicPresentation Q)
    {n : ℕ} (hn : Module.finrank K P.spinorModule = n) :
    CliffordAlgebra Q ≃ₐ[K] Matrix (Fin n) (Fin n) K :=
  let bW := Module.finBasis K P.W
  letI : FiniteDimensional K P.spinorModule := bW.ExteriorAlgebra.finiteDimensional_of_finite
  let b : Module.Basis (Fin n) K P.spinorModule := Module.finBasisOfFinrankEq K P.spinorModule hn
  P.cliffordEquivEnd.trans (LinearMap.toMatrixAlgEquiv b)
noncomputable def evenCliffordAction (P : HyperbolicPresentation Q) :
    CliffordAlgebra.even Q →ₐ[K] Module.End K (P.evenSpinorModule) :=
  evenHyperbolicCliffordAction (K := K) (Q := Q) (W := P.W) P.iso
noncomputable def oddCliffordAction (P : HyperbolicPresentation Q) :
    CliffordAlgebra.even Q →ₐ[K] Module.End K (P.oddSpinorModule) :=
  oddHyperbolicCliffordAction (K := K) (Q := Q) (W := P.W) P.iso
noncomputable abbrev evenCliffordModule (P : HyperbolicPresentation Q) :
    Module (CliffordAlgebra.even Q) (P.evenSpinorModule) :=
  evenHyperbolicCliffordModule (K := K) (Q := Q) (W := P.W) P.iso
noncomputable abbrev oddCliffordModule (P : HyperbolicPresentation Q) :
    Module (CliffordAlgebra.even Q) (P.oddSpinorModule) :=
  oddHyperbolicCliffordModule (K := K) (Q := Q) (W := P.W) P.iso
@[simp] theorem evenCliffordModule_smul (P : HyperbolicPresentation Q)
    (a : CliffordAlgebra.even Q) (x : P.evenSpinorModule) :
    letI := P.evenCliffordModule
    a • x = P.evenCliffordAction a x := rfl
@[simp] theorem oddCliffordModule_smul (P : HyperbolicPresentation Q)
    (a : CliffordAlgebra.even Q) (x : P.oddSpinorModule) :
    letI := P.oddCliffordModule
    a • x = P.oddCliffordAction a x := rfl
noncomputable def evenCliffordEquivProdEnd [FiniteDimensional K V] (P : HyperbolicPresentation Q) :
    CliffordAlgebra.even Q ≃ₐ[K]
      Module.End K P.evenSpinorModule × Module.End K P.oddSpinorModule :=
  evenHyperbolicCliffordEquivProdEnd (K := K) (Q := Q) (W := P.W) P.iso
@[simp] theorem evenCliffordEquivProdEnd_apply [FiniteDimensional K V] (P : HyperbolicPresentation Q)
    (a : CliffordAlgebra.even Q) :
    P.evenCliffordEquivProdEnd a = (P.evenCliffordAction a, P.oddCliffordAction a) :=
  rfl
noncomputable def evenCliffordEquivProdMatrix [FiniteDimensional K V] (P : HyperbolicPresentation Q)
    (hW : 0 < Module.finrank K P.W) :
    CliffordAlgebra.even Q ≃ₐ[K]
      Matrix (Fin (2 ^ (Module.finrank K P.W - 1)))
          (Fin (2 ^ (Module.finrank K P.W - 1))) K ×
        Matrix (Fin (2 ^ (Module.finrank K P.W - 1)))
          (Fin (2 ^ (Module.finrank K P.W - 1))) K := by
  let bW := Module.finBasis K P.W
  letI : FiniteDimensional K P.spinorModule := bW.ExteriorAlgebra.finiteDimensional_of_finite
  let hEven : Module.finrank K P.evenSpinorModule = 2 ^ (Module.finrank K P.W - 1) :=
    finrank_evenSpinorModule (K := K) (Q := Q) P hW
  let hOdd : Module.finrank K P.oddSpinorModule = 2 ^ (Module.finrank K P.W - 1) :=
    finrank_oddSpinorModule (K := K) (Q := Q) P hW
  let bEven :
      Module.Basis (Fin (2 ^ (Module.finrank K P.W - 1))) K P.evenSpinorModule :=
    Module.finBasisOfFinrankEq K P.evenSpinorModule hEven
  let bOdd :
      Module.Basis (Fin (2 ^ (Module.finrank K P.W - 1))) K P.oddSpinorModule :=
    Module.finBasisOfFinrankEq K P.oddSpinorModule hOdd
  exact P.evenCliffordEquivProdEnd.trans
    (AlgEquiv.prodCongr (LinearMap.toMatrixAlgEquiv bEven) (LinearMap.toMatrixAlgEquiv bOdd))
theorem spinRepresentation_mem_even (P : HyperbolicPresentation Q)
    {g : spinGroup Q} {x : P.spinorModule} (hx : x ∈ P.evenSpinorModule) :
    P.spinRepresentation g x ∈ P.evenSpinorModule :=
  hyperbolicSpinRepresentation_mem_evenExteriorSubmodule
    (K := K) (Q := Q) (W := P.W) P.iso hx
theorem spinRepresentation_mem_odd (P : HyperbolicPresentation Q)
    {g : spinGroup Q} {x : P.spinorModule} (hx : x ∈ P.oddSpinorModule) :
    P.spinRepresentation g x ∈ P.oddSpinorModule :=
  hyperbolicSpinRepresentation_mem_oddExteriorSubmodule
    (K := K) (Q := Q) (W := P.W) P.iso hx
noncomputable def evenSpinRepresentation (P : HyperbolicPresentation Q) :
    spinGroup Q →* Module.End K (P.evenSpinorModule) :=
  evenHyperbolicSpinRepresentation (K := K) (Q := Q) (W := P.W) P.iso
noncomputable def oddSpinRepresentation (P : HyperbolicPresentation Q) :
    spinGroup Q →* Module.End K (P.oddSpinorModule) :=
  oddHyperbolicSpinRepresentation (K := K) (Q := Q) (W := P.W) P.iso
section FiniteDimensional
variable [FiniteDimensional K V]
noncomputable abbrev positiveChiralSpinorModule (P : HyperbolicPresentation Q) :=
  positiveChiral (R := K) (M := P.W) (0 : QuadraticForm K P.W)
noncomputable abbrev negativeChiralSpinorModule (P : HyperbolicPresentation Q) :=
  negativeChiral (R := K) (M := P.W) (0 : QuadraticForm K P.W)
omit [FiniteDimensional K V] in
@[simp] theorem positiveChiralSpinorModule_eq_evenSpinorModule (P : HyperbolicPresentation Q) :
    P.positiveChiralSpinorModule = P.evenSpinorModule := by
  simpa [positiveChiralSpinorModule, evenSpinorModule] using
    (positiveChiral_zero_eq_evenExteriorSubmodule (K := K) (W := P.W))
omit [FiniteDimensional K V] in
@[simp] theorem negativeChiralSpinorModule_eq_oddSpinorModule (P : HyperbolicPresentation Q) :
    P.negativeChiralSpinorModule = P.oddSpinorModule := by
  simpa [negativeChiralSpinorModule, oddSpinorModule] using
    (negativeChiral_zero_eq_oddExteriorSubmodule (K := K) (W := P.W))
noncomputable def positiveChiralLinearEquivEven (P : HyperbolicPresentation Q) :
    P.positiveChiralSpinorModule ≃ₗ[K] P.evenSpinorModule :=
  LinearEquiv.ofEq P.positiveChiralSpinorModule P.evenSpinorModule
    (positiveChiralSpinorModule_eq_evenSpinorModule (P := P))
noncomputable def negativeChiralLinearEquivOdd (P : HyperbolicPresentation Q) :
    P.negativeChiralSpinorModule ≃ₗ[K] P.oddSpinorModule :=
  LinearEquiv.ofEq P.negativeChiralSpinorModule P.oddSpinorModule
    (negativeChiralSpinorModule_eq_oddSpinorModule (P := P))
noncomputable def positiveChiralCliffordAction (P : HyperbolicPresentation Q) :
    CliffordAlgebra.even Q →ₐ[K] Module.End K (P.positiveChiralSpinorModule) :=
  (LinearEquiv.conjAlgEquiv K (P.positiveChiralLinearEquivEven).symm).toAlgHom.comp
    P.evenCliffordAction
noncomputable def negativeChiralCliffordAction (P : HyperbolicPresentation Q) :
    CliffordAlgebra.even Q →ₐ[K] Module.End K (P.negativeChiralSpinorModule) :=
  (LinearEquiv.conjAlgEquiv K (P.negativeChiralLinearEquivOdd).symm).toAlgHom.comp
    P.oddCliffordAction
noncomputable abbrev positiveChiralCliffordModule (P : HyperbolicPresentation Q) :
    Module (CliffordAlgebra.even Q) (P.positiveChiralSpinorModule) :=
  Module.compHom (P.positiveChiralSpinorModule) (P.positiveChiralCliffordAction.toRingHom)
noncomputable abbrev negativeChiralCliffordModule (P : HyperbolicPresentation Q) :
    Module (CliffordAlgebra.even Q) (P.negativeChiralSpinorModule) :=
  Module.compHom (P.negativeChiralSpinorModule) (P.negativeChiralCliffordAction.toRingHom)
omit [FiniteDimensional K V] in
@[simp] theorem positiveChiralCliffordModule_smul (P : HyperbolicPresentation Q)
    (a : CliffordAlgebra.even Q) (x : P.positiveChiralSpinorModule) :
    letI := P.positiveChiralCliffordModule
    a • x = P.positiveChiralCliffordAction a x := rfl
omit [FiniteDimensional K V] in
@[simp] theorem negativeChiralCliffordModule_smul (P : HyperbolicPresentation Q)
    (a : CliffordAlgebra.even Q) (x : P.negativeChiralSpinorModule) :
    letI := P.negativeChiralCliffordModule
    a • x = P.negativeChiralCliffordAction a x := rfl
noncomputable def positiveChiralCliffordLinearEquivEven (P : HyperbolicPresentation Q) :
    letI := P.positiveChiralCliffordModule
    letI := P.evenCliffordModule
    P.positiveChiralSpinorModule ≃ₗ[CliffordAlgebra.even Q] P.evenSpinorModule := by
  letI := P.positiveChiralCliffordModule
  letI := P.evenCliffordModule
  refine
    { toFun := P.positiveChiralLinearEquivEven
      invFun := (P.positiveChiralLinearEquivEven).symm
      left_inv := (P.positiveChiralLinearEquivEven).left_inv
      right_inv := (P.positiveChiralLinearEquivEven).right_inv
      map_add' := (P.positiveChiralLinearEquivEven).map_add
      map_smul' := ?_ }
  intro a x
  rw [positiveChiralCliffordModule_smul, evenCliffordModule_smul]
  simp [positiveChiralCliffordAction, LinearEquiv.conjAlgEquiv_apply]
noncomputable def negativeChiralCliffordLinearEquivOdd (P : HyperbolicPresentation Q) :
    letI := P.negativeChiralCliffordModule
    letI := P.oddCliffordModule
    P.negativeChiralSpinorModule ≃ₗ[CliffordAlgebra.even Q] P.oddSpinorModule := by
  letI := P.negativeChiralCliffordModule
  letI := P.oddCliffordModule
  refine
    { toFun := P.negativeChiralLinearEquivOdd
      invFun := (P.negativeChiralLinearEquivOdd).symm
      left_inv := (P.negativeChiralLinearEquivOdd).left_inv
      right_inv := (P.negativeChiralLinearEquivOdd).right_inv
      map_add' := (P.negativeChiralLinearEquivOdd).map_add
      map_smul' := ?_ }
  intro a x
  rw [negativeChiralCliffordModule_smul, oddCliffordModule_smul]
  simp [negativeChiralCliffordAction, LinearEquiv.conjAlgEquiv_apply]
omit [FiniteDimensional K V] in
/-- The spin action induced by an explicit hyperbolic presentation preserves the positive-chiral
half of the chosen model. -/
theorem spinRepresentation_mem_positiveChiral (P : HyperbolicPresentation Q)
    {g : spinGroup Q} {x : P.spinorModule} (hx : x ∈ P.positiveChiralSpinorModule) :
    P.spinRepresentation g x ∈ P.positiveChiralSpinorModule := by
  have hx' : x ∈ P.evenSpinorModule := by
    simpa [positiveChiralSpinorModule_eq_evenSpinorModule (P := P)] using hx
  have h := P.spinRepresentation_mem_even (g := g) (x := x) hx'
  simpa [positiveChiralSpinorModule_eq_evenSpinorModule (P := P)] using h
omit [FiniteDimensional K V] in
/-- The spin action induced by an explicit hyperbolic presentation preserves the negative-chiral
half of the chosen model. -/
theorem spinRepresentation_mem_negativeChiral (P : HyperbolicPresentation Q)
    {g : spinGroup Q} {x : P.spinorModule} (hx : x ∈ P.negativeChiralSpinorModule) :
    P.spinRepresentation g x ∈ P.negativeChiralSpinorModule := by
  have hx' : x ∈ P.oddSpinorModule := by
    simpa [negativeChiralSpinorModule_eq_oddSpinorModule (P := P)] using hx
  have h := P.spinRepresentation_mem_odd (g := g) (x := x) hx'
  simpa [negativeChiralSpinorModule_eq_oddSpinorModule (P := P)] using h
noncomputable def positiveChiralSpinRepresentation (P : HyperbolicPresentation Q) :
    spinGroup Q →* Module.End K (P.positiveChiralSpinorModule) where
  toFun g :=
    LinearMap.restrict (P.spinRepresentation g)
      (fun x hx => P.spinRepresentation_mem_positiveChiral (g := g) hx)
  map_one' := by
    ext x
    simp [LinearMap.restrict_apply]
  map_mul' g h := by
    ext x
    simp [LinearMap.restrict_apply]
noncomputable def negativeChiralSpinRepresentation (P : HyperbolicPresentation Q) :
    spinGroup Q →* Module.End K (P.negativeChiralSpinorModule) where
  toFun g :=
    LinearMap.restrict (P.spinRepresentation g)
      (fun x hx => P.spinRepresentation_mem_negativeChiral (g := g) hx)
  map_one' := by
    ext x
    simp [LinearMap.restrict_apply]
  map_mul' g h := by
    ext x
    simp [LinearMap.restrict_apply]
omit [FiniteDimensional K V] in
/-- A scalar spin element acts by the matching scalar on the positive-chiral half. -/
theorem positiveChiralSpinRepresentation_eq_algebraMap_of_coe_eq_algebraMap
    (P : HyperbolicPresentation Q) (x : spinGroup Q) (r : K)
    (hx : (x : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) r) :
    P.positiveChiralSpinRepresentation x =
      algebraMap K (Module.End K P.positiveChiralSpinorModule) r := by
  ext v
  change P.spinRepresentation x (v : P.spinorModule) = r • (v : P.spinorModule)
  exact P.spinRepresentation_apply_of_coe_eq_algebraMap x r hx v
omit [FiniteDimensional K V] in
/-- A scalar spin element acts by the matching scalar on the negative-chiral half. -/
theorem negativeChiralSpinRepresentation_eq_algebraMap_of_coe_eq_algebraMap
    (P : HyperbolicPresentation Q) (x : spinGroup Q) (r : K)
    (hx : (x : CliffordAlgebra Q) = algebraMap K (CliffordAlgebra Q) r) :
    P.negativeChiralSpinRepresentation x =
      algebraMap K (Module.End K P.negativeChiralSpinorModule) r := by
  ext v
  change P.spinRepresentation x (v : P.spinorModule) = r • (v : P.spinorModule)
  exact P.spinRepresentation_apply_of_coe_eq_algebraMap x r hx v
theorem positiveChiralSubmodule_map_spinRepresentation_eq_self_of_spinIsometryRepresentation_eq_one
    (P : HyperbolicPresentation Q) (x : spinGroup Q)
    (hx : spinIsometryRepresentation (Q := Q) x = 1)
    (L : Submodule K P.positiveChiralSpinorModule) :
    L.map (P.positiveChiralSpinRepresentation x) = L := by
  rcases (P.spinIsometryRepresentation_eq_one_iff_coe_eq_one_or_neg_one x).mp hx with hx1 | hxneg
  · have hspin :
        P.positiveChiralSpinRepresentation x =
          algebraMap K (Module.End K P.positiveChiralSpinorModule) 1 :=
      P.positiveChiralSpinRepresentation_eq_algebraMap_of_coe_eq_algebraMap x 1 (by simpa using hx1)
    rw [hspin]
    simpa using submodule_map_one_eq L
  · have hspin :
        P.positiveChiralSpinRepresentation x =
          algebraMap K (Module.End K P.positiveChiralSpinorModule) (-1) :=
      P.positiveChiralSpinRepresentation_eq_algebraMap_of_coe_eq_algebraMap x (-1) (by simpa using hxneg)
    rw [hspin]
    exact submodule_map_algebraMap_neg_one_eq L
theorem negativeChiralSubmodule_map_spinRepresentation_eq_self_of_spinIsometryRepresentation_eq_one
    (P : HyperbolicPresentation Q) (x : spinGroup Q)
    (hx : spinIsometryRepresentation (Q := Q) x = 1)
    (L : Submodule K P.negativeChiralSpinorModule) :
    L.map (P.negativeChiralSpinRepresentation x) = L := by
  rcases (P.spinIsometryRepresentation_eq_one_iff_coe_eq_one_or_neg_one x).mp hx with hx1 | hxneg
  · have hspin :
        P.negativeChiralSpinRepresentation x =
          algebraMap K (Module.End K P.negativeChiralSpinorModule) 1 :=
      P.negativeChiralSpinRepresentation_eq_algebraMap_of_coe_eq_algebraMap x 1 (by simpa using hx1)
    rw [hspin]
    simpa using submodule_map_one_eq L
  · have hspin :
        P.negativeChiralSpinRepresentation x =
          algebraMap K (Module.End K P.negativeChiralSpinorModule) (-1) :=
      P.negativeChiralSpinRepresentation_eq_algebraMap_of_coe_eq_algebraMap x (-1) (by simpa using hxneg)
    rw [hspin]
    exact submodule_map_algebraMap_neg_one_eq L
theorem positiveChiralSubmodule_map_spinRepresentation_eq_of_spinIsometryRepresentation_eq
    (P : HyperbolicPresentation Q) {x y : spinGroup Q}
    (hxy : spinIsometryRepresentation (Q := Q) x = spinIsometryRepresentation (Q := Q) y)
    (L : Submodule K P.positiveChiralSpinorModule) :
    L.map (P.positiveChiralSpinRepresentation x) =
      L.map (P.positiveChiralSpinRepresentation y) := by
  have hker : spinIsometryRepresentation (Q := Q) (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, hxy, mul_inv_cancel]
  have hfix :
      (L.map (P.positiveChiralSpinRepresentation y)).map
          (P.positiveChiralSpinRepresentation (x * y⁻¹)) =
        L.map (P.positiveChiralSpinRepresentation y) :=
    P.positiveChiralSubmodule_map_spinRepresentation_eq_self_of_spinIsometryRepresentation_eq_one
      (x * y⁻¹) hker (L.map (P.positiveChiralSpinRepresentation y))
  have hx_decomp : x = (x * y⁻¹) * y := by
    simp
  have hprod :
      P.positiveChiralSpinRepresentation x =
        P.positiveChiralSpinRepresentation (x * y⁻¹) *
          P.positiveChiralSpinRepresentation y := by
    calc
      P.positiveChiralSpinRepresentation x =
          P.positiveChiralSpinRepresentation ((x * y⁻¹) * y) :=
        congrArg P.positiveChiralSpinRepresentation hx_decomp
      _ = P.positiveChiralSpinRepresentation (x * y⁻¹) *
          P.positiveChiralSpinRepresentation y :=
        map_mul P.positiveChiralSpinRepresentation (x * y⁻¹) y
  calc
    L.map (P.positiveChiralSpinRepresentation x)
        = L.map
        (P.positiveChiralSpinRepresentation (x * y⁻¹) * P.positiveChiralSpinRepresentation y) := by
      rw [hprod]
    _ = (L.map (P.positiveChiralSpinRepresentation y)).map
        (P.positiveChiralSpinRepresentation (x * y⁻¹)) := by
      exact submodule_map_mul_end_eq L (P.positiveChiralSpinRepresentation (x * y⁻¹))
        (P.positiveChiralSpinRepresentation y)
    _ = L.map (P.positiveChiralSpinRepresentation y) := hfix
theorem negativeChiralSubmodule_map_spinRepresentation_eq_of_spinIsometryRepresentation_eq
    (P : HyperbolicPresentation Q) {x y : spinGroup Q}
    (hxy : spinIsometryRepresentation (Q := Q) x = spinIsometryRepresentation (Q := Q) y)
    (L : Submodule K P.negativeChiralSpinorModule) :
    L.map (P.negativeChiralSpinRepresentation x) =
      L.map (P.negativeChiralSpinRepresentation y) := by
  have hker : spinIsometryRepresentation (Q := Q) (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, hxy, mul_inv_cancel]
  have hfix :
      (L.map (P.negativeChiralSpinRepresentation y)).map
          (P.negativeChiralSpinRepresentation (x * y⁻¹)) =
        L.map (P.negativeChiralSpinRepresentation y) :=
    P.negativeChiralSubmodule_map_spinRepresentation_eq_self_of_spinIsometryRepresentation_eq_one
      (x * y⁻¹) hker (L.map (P.negativeChiralSpinRepresentation y))
  have hx_decomp : x = (x * y⁻¹) * y := by
    simp
  have hprod :
      P.negativeChiralSpinRepresentation x =
        P.negativeChiralSpinRepresentation (x * y⁻¹) *
          P.negativeChiralSpinRepresentation y := by
    calc
      P.negativeChiralSpinRepresentation x =
          P.negativeChiralSpinRepresentation ((x * y⁻¹) * y) :=
        congrArg P.negativeChiralSpinRepresentation hx_decomp
      _ = P.negativeChiralSpinRepresentation (x * y⁻¹) *
          P.negativeChiralSpinRepresentation y :=
        map_mul P.negativeChiralSpinRepresentation (x * y⁻¹) y
  calc
    L.map (P.negativeChiralSpinRepresentation x)
        = L.map
        (P.negativeChiralSpinRepresentation (x * y⁻¹) * P.negativeChiralSpinRepresentation y) := by
      rw [hprod]
    _ = (L.map (P.negativeChiralSpinRepresentation y)).map
        (P.negativeChiralSpinRepresentation (x * y⁻¹)) := by
      exact submodule_map_mul_end_eq L (P.negativeChiralSpinRepresentation (x * y⁻¹))
        (P.negativeChiralSpinRepresentation y)
    _ = L.map (P.negativeChiralSpinRepresentation y) := hfix
noncomputable def positiveChiralSpinIsometryImageSubmoduleAction
    (P : HyperbolicPresentation Q)
    (g : MonoidHom.range (spinIsometryRepresentation (Q := Q)))
    (L : Submodule K P.positiveChiralSpinorModule) : Submodule K P.positiveChiralSpinorModule :=
  L.map (P.positiveChiralSpinRepresentation (Classical.choose g.property))
theorem positiveChiralSpinIsometryImageSubmoduleAction_eq_map
    (P : HyperbolicPresentation Q)
    (g : MonoidHom.range (spinIsometryRepresentation (Q := Q)))
    (x : spinGroup Q) (hx : spinIsometryRepresentation (Q := Q) x = g)
    (L : Submodule K P.positiveChiralSpinorModule) :
    P.positiveChiralSpinIsometryImageSubmoduleAction g L =
      L.map (P.positiveChiralSpinRepresentation x) := by
  have hchoose :
      spinIsometryRepresentation (Q := Q) (Classical.choose g.property) =
        spinIsometryRepresentation (Q := Q) x := by
    rw [Classical.choose_spec g.property, hx]
  exact P.positiveChiralSubmodule_map_spinRepresentation_eq_of_spinIsometryRepresentation_eq
    hchoose L
@[simp] theorem positiveChiralSpinIsometryImageSubmoduleAction_one
    (P : HyperbolicPresentation Q) (L : Submodule K P.positiveChiralSpinorModule) :
    P.positiveChiralSpinIsometryImageSubmoduleAction 1 L = L := by
  rw [P.positiveChiralSpinIsometryImageSubmoduleAction_eq_map 1 1
    ((spinIsometryRepresentation (Q := Q)).map_one) L]
  simpa using submodule_map_one_eq L
noncomputable def negativeChiralSpinIsometryImageSubmoduleAction
    (P : HyperbolicPresentation Q)
    (g : MonoidHom.range (spinIsometryRepresentation (Q := Q)))
    (L : Submodule K P.negativeChiralSpinorModule) : Submodule K P.negativeChiralSpinorModule :=
  L.map (P.negativeChiralSpinRepresentation (Classical.choose g.property))
theorem negativeChiralSpinIsometryImageSubmoduleAction_eq_map
    (P : HyperbolicPresentation Q)
    (g : MonoidHom.range (spinIsometryRepresentation (Q := Q)))
    (x : spinGroup Q) (hx : spinIsometryRepresentation (Q := Q) x = g)
    (L : Submodule K P.negativeChiralSpinorModule) :
    P.negativeChiralSpinIsometryImageSubmoduleAction g L =
      L.map (P.negativeChiralSpinRepresentation x) := by
  have hchoose :
      spinIsometryRepresentation (Q := Q) (Classical.choose g.property) =
        spinIsometryRepresentation (Q := Q) x := by
    rw [Classical.choose_spec g.property, hx]
  exact P.negativeChiralSubmodule_map_spinRepresentation_eq_of_spinIsometryRepresentation_eq
    hchoose L
@[simp] theorem negativeChiralSpinIsometryImageSubmoduleAction_one
    (P : HyperbolicPresentation Q) (L : Submodule K P.negativeChiralSpinorModule) :
    P.negativeChiralSpinIsometryImageSubmoduleAction 1 L = L := by
  rw [P.negativeChiralSpinIsometryImageSubmoduleAction_eq_map 1 1
    ((spinIsometryRepresentation (Q := Q)).map_one) L]
  simpa using submodule_map_one_eq L
noncomputable abbrev positiveChiralSpinMulAction (P : HyperbolicPresentation Q) :
    MulAction (spinGroup Q) (P.positiveChiralSpinorModule) :=
  MulAction.compHom (P.positiveChiralSpinorModule) (P.positiveChiralSpinRepresentation)
omit [FiniteDimensional K V] in
@[simp] theorem positiveChiralSpinMulAction_smul (P : HyperbolicPresentation Q)
    (g : spinGroup Q) (x : P.positiveChiralSpinorModule) :
    letI := P.positiveChiralSpinMulAction
    g • x = P.positiveChiralSpinRepresentation g x := rfl
noncomputable abbrev negativeChiralSpinMulAction (P : HyperbolicPresentation Q) :
    MulAction (spinGroup Q) (P.negativeChiralSpinorModule) :=
  MulAction.compHom (P.negativeChiralSpinorModule) (P.negativeChiralSpinRepresentation)
omit [FiniteDimensional K V] in
@[simp] theorem negativeChiralSpinMulAction_smul (P : HyperbolicPresentation Q)
    (g : spinGroup Q) (x : P.negativeChiralSpinorModule) :
    letI := P.negativeChiralSpinMulAction
    g • x = P.negativeChiralSpinRepresentation g x := rfl
end FiniteDimensional
end InvertibleTwo
section SplitConstructor
variable [FiniteDimensional K V]
variable [Invertible (2 : K)]
variable {W U : Submodule K V}
noncomputable def ofIsCompl
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W)
    (hsplit : Module.finrank K V = 2 * Module.finrank K W) (hWU : IsCompl W U) :
    HyperbolicPresentation Q where
  W := W
  iso := QuadraticForm.splitIsometryEquivOfIsCompl
    (K := K) (Q := Q) (W := W) (U := U) hQ hW hsplit hWU
@[simp] theorem ofIsCompl_W
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W)
    (hsplit : Module.finrank K V = 2 * Module.finrank K W) (hWU : IsCompl W U) :
    (ofIsCompl (K := K) (Q := Q) (W := W) (U := U) hQ hW hsplit hWU).W = W := rfl
@[simp] theorem ofIsCompl_iso
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W)
    (hsplit : Module.finrank K V = 2 * Module.finrank K W) (hWU : IsCompl W U) :
    (ofIsCompl (K := K) (Q := Q) (W := W) (U := U) hQ hW hsplit hWU).iso =
      QuadraticForm.splitIsometryEquivOfIsCompl
        (K := K) (Q := Q) (W := W) (U := U) hQ hW hsplit hWU := rfl
end SplitConstructor
section WittFactorConstructor
variable [FiniteDimensional K V]
variable [Invertible (2 : K)]
variable {W U : Submodule K V}
noncomputable def wittFactorOfIsCompl
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W) (hWU : IsCompl W U) :
    HyperbolicPresentation
      (QuadraticForm.orthogonalAmbientWittResidualQuadraticFormOfIsCompl (K := K) Q W U) where
  W := QuadraticForm.orthogonalAmbientWittSubspaceOfIsCompl (K := K) Q W U
  iso :=
    let eW := QuadraticForm.orthogonalAmbientWittSubspaceEquivOfIsCompl (K := K) Q W U
    (QuadraticForm.orthogonalAmbientWittResidualSplitIsometryEquivOfIsCompl
      (K := K) (Q := Q) (W := W) (U := U) hQ hW hWU).trans
      (QuadraticForm.dualProdIsometry (R := K) eW.symm)
@[simp] theorem wittFactorOfIsCompl_W
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W) (hWU : IsCompl W U) :
    (wittFactorOfIsCompl (K := K) (Q := Q) (W := W) (U := U) hQ hW hWU).W =
      QuadraticForm.orthogonalAmbientWittSubspaceOfIsCompl (K := K) Q W U := rfl
noncomputable def canonicalWittFactor (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    HyperbolicPresentation
      (QuadraticForm.orthogonalAmbientWittResidualQuadraticFormOfIsCompl
        (K := K) Q Q.wittSubspace Q.wittSubspaceComplement) :=
  wittFactorOfIsCompl
    (K := K) (Q := Q) (W := Q.wittSubspace) (U := Q.wittSubspaceComplement)
    hQ Q.wittSubspace_isTotallyIsotropic Q.wittSubspaceComplement_isCompl
@[simp] theorem canonicalWittFactor_W (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    (canonicalWittFactor (K := K) Q hQ).W =
      QuadraticForm.orthogonalAmbientWittSubspaceOfIsCompl
        (K := K) Q Q.wittSubspace Q.wittSubspaceComplement := rfl
end WittFactorConstructor
end HyperbolicPresentation
structure WittPresentation (Q : QuadraticForm K V) where
  W : Submodule K V
  residualSubspace : Submodule K V
  iso : Q.IsometryEquiv ((QuadraticForm.dualProd K W).prod (Q.comp residualSubspace.subtype))
namespace WittPresentation
variable {Q : QuadraticForm K V}
abbrev residualForm (P : WittPresentation Q) : QuadraticForm K P.residualSubspace :=
  Q.comp P.residualSubspace.subtype
section Constructors
variable [FiniteDimensional K V]
variable [Invertible (2 : K)]
variable {W U : Submodule K V}
noncomputable def ofIsCompl
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W) (hWU : IsCompl W U) :
    WittPresentation Q where
  W := W
  residualSubspace := QuadraticForm.ambientWittResidualSubspaceOfIsCompl (K := K) Q W U
  iso := QuadraticForm.wittIsometryEquivOfIsCompl (K := K) (Q := Q) (W := W) (U := U) hQ hW hWU
@[simp] theorem ofIsCompl_W
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W) (hWU : IsCompl W U) :
    (ofIsCompl (K := K) (Q := Q) (W := W) (U := U) hQ hW hWU).W = W := rfl
@[simp] theorem ofIsCompl_residualSubspace
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W) (hWU : IsCompl W U) :
    (ofIsCompl (K := K) (Q := Q) (W := W) (U := U) hQ hW hWU).residualSubspace =
      QuadraticForm.ambientWittResidualSubspaceOfIsCompl (K := K) Q W U := rfl
@[simp] theorem ofIsCompl_iso
    (hQ : Q.Nondegenerate) (hW : Q.IsTotallyIsotropic W) (hWU : IsCompl W U) :
    (ofIsCompl (K := K) (Q := Q) (W := W) (U := U) hQ hW hWU).iso =
      QuadraticForm.wittIsometryEquivOfIsCompl (K := K) (Q := Q) (W := W) (U := U) hQ hW hWU := rfl
noncomputable def canonical (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    WittPresentation Q :=
  ofIsCompl
    (K := K) (Q := Q) (W := Q.wittSubspace) (U := Q.wittSubspaceComplement)
    hQ Q.wittSubspace_isTotallyIsotropic Q.wittSubspaceComplement_isCompl
@[simp] theorem canonical_W (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    (canonical (K := K) Q hQ).W = Q.wittSubspace := rfl
@[simp] theorem canonical_residualSubspace (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    (canonical (K := K) Q hQ).residualSubspace =
      QuadraticForm.ambientWittResidualSubspaceOfIsCompl
        (K := K) Q Q.wittSubspace Q.wittSubspaceComplement := rfl
@[simp] theorem canonical_iso (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    (canonical (K := K) Q hQ).iso =
      QuadraticForm.wittIsometryEquivOfIsCompl
        (K := K) (Q := Q) (W := Q.wittSubspace) (U := Q.wittSubspaceComplement)
        hQ Q.wittSubspace_isTotallyIsotropic Q.wittSubspaceComplement_isCompl := rfl
end Constructors
end WittPresentation
section CanonicalWittPresentation
variable [FiniteDimensional K V]
variable {Q : QuadraticForm K V}
noncomputable def wittPresentation (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    HyperbolicPresentation Q where
  W := Q.wittSubspace
  iso := e
@[simp] theorem wittPresentation_W (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    (wittPresentation (K := K) Q e).W = Q.wittSubspace := rfl
@[simp] theorem wittPresentation_iso (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    (wittPresentation (K := K) Q e).iso = e := rfl
section InvertibleTwo
variable [Invertible (2 : K)]
noncomputable def wittCliffordAction (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    CliffordAlgebra Q →ₐ[K] Module.End K (WittExteriorModel (K := K) Q) :=
  HyperbolicPresentation.cliffordAction (K := K) (Q := Q) (wittPresentation (K := K) Q e)
noncomputable abbrev wittCliffordModule (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    Module (CliffordAlgebra Q) (WittExteriorModel (K := K) Q) :=
  HyperbolicPresentation.cliffordModule (K := K) (Q := Q) (wittPresentation (K := K) Q e)
@[simp] theorem wittCliffordModule_smul (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace))
    (a : CliffordAlgebra Q) (x : WittExteriorModel (K := K) Q) :
    letI := wittCliffordModule (K := K) Q e
    a • x = wittCliffordAction (K := K) Q e a x := rfl
noncomputable def wittSpinRepresentation (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    spinGroup Q →* Module.End K (WittExteriorModel (K := K) Q) :=
  HyperbolicPresentation.spinRepresentation (K := K) (Q := Q) (wittPresentation (K := K) Q e)
noncomputable abbrev positiveWittExterior (Q : QuadraticForm K V) :=
  positiveChiral (R := K) (M := Q.wittSubspace) (0 : QuadraticForm K Q.wittSubspace)
noncomputable abbrev negativeWittExterior (Q : QuadraticForm K V) :=
  negativeChiral (R := K) (M := Q.wittSubspace) (0 : QuadraticForm K Q.wittSubspace)
@[simp] theorem positiveWittExterior_eq_evenWittExterior (Q : QuadraticForm K V) :
    positiveWittExterior (K := K) Q = evenWittExterior (K := K) Q := by
  simpa [positiveWittExterior, evenWittExterior] using
    (positiveChiral_zero_eq_evenExteriorSubmodule (K := K) (W := Q.wittSubspace))
@[simp] theorem negativeWittExterior_eq_oddWittExterior (Q : QuadraticForm K V) :
    negativeWittExterior (K := K) Q = oddWittExterior (K := K) Q := by
  simpa [negativeWittExterior, oddWittExterior] using
    (negativeChiral_zero_eq_oddExteriorSubmodule (K := K) (W := Q.wittSubspace))
noncomputable def positiveWittCliffordAction (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    CliffordAlgebra.even Q →ₐ[K] Module.End K (positiveWittExterior (K := K) Q) :=
  HyperbolicPresentation.positiveChiralCliffordAction
    (K := K) (Q := Q) (wittPresentation (K := K) Q e)
noncomputable def negativeWittCliffordAction (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    CliffordAlgebra.even Q →ₐ[K] Module.End K (negativeWittExterior (K := K) Q) :=
  HyperbolicPresentation.negativeChiralCliffordAction
    (K := K) (Q := Q) (wittPresentation (K := K) Q e)
noncomputable abbrev positiveWittCliffordModule (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    Module (CliffordAlgebra.even Q) (positiveWittExterior (K := K) Q) :=
  HyperbolicPresentation.positiveChiralCliffordModule
    (K := K) (Q := Q) (wittPresentation (K := K) Q e)
noncomputable abbrev negativeWittCliffordModule (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    Module (CliffordAlgebra.even Q) (negativeWittExterior (K := K) Q) :=
  HyperbolicPresentation.negativeChiralCliffordModule
    (K := K) (Q := Q) (wittPresentation (K := K) Q e)
noncomputable abbrev wittSpinMulAction (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    MulAction (spinGroup Q) (WittExteriorModel (K := K) Q) :=
  HyperbolicPresentation.spinMulAction (K := K) (Q := Q) (wittPresentation (K := K) Q e)
noncomputable def wittCliffordEquivEnd [FiniteDimensional K V] (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    CliffordAlgebra Q ≃ₐ[K] Module.End K (WittExteriorModel (K := K) Q) :=
  (wittPresentation (K := K) Q e).cliffordEquivEnd
noncomputable def wittCliffordEquivMatrix [FiniteDimensional K V] (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    CliffordAlgebra Q ≃ₐ[K]
      Matrix (Fin (2 ^ (Module.finrank K V / 2))) (Fin (2 ^ (Module.finrank K V / 2))) K :=
  let hdim : Module.finrank K (WittExteriorModel (K := K) Q) = 2 ^ (Module.finrank K V / 2) :=
    finrank_wittExteriorModel_of_hyperbolic (K := K) Q e
  (wittPresentation (K := K) Q e).cliffordEquivMatrixOfFinrankEq hdim
noncomputable def evenWittCliffordAction (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    CliffordAlgebra.even Q →ₐ[K] Module.End K (evenWittExterior (K := K) Q) :=
  HyperbolicPresentation.evenCliffordAction
    (K := K) (Q := Q) (P := wittPresentation (K := K) Q e)
noncomputable def oddWittCliffordAction (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    CliffordAlgebra.even Q →ₐ[K] Module.End K (oddWittExterior (K := K) Q) :=
  HyperbolicPresentation.oddCliffordAction
    (K := K) (Q := Q) (P := wittPresentation (K := K) Q e)
noncomputable abbrev evenWittCliffordModule (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    Module (CliffordAlgebra.even Q) (evenWittExterior (K := K) Q) :=
  HyperbolicPresentation.evenCliffordModule
    (K := K) (Q := Q) (P := wittPresentation (K := K) Q e)
noncomputable abbrev oddWittCliffordModule (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    Module (CliffordAlgebra.even Q) (oddWittExterior (K := K) Q) :=
  HyperbolicPresentation.oddCliffordModule
    (K := K) (Q := Q) (P := wittPresentation (K := K) Q e)
noncomputable def evenWittCliffordEquivProdEnd [FiniteDimensional K V] (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    CliffordAlgebra.even Q ≃ₐ[K]
      Module.End K (evenWittExterior (K := K) Q) ×
        Module.End K (oddWittExterior (K := K) Q) :=
  (wittPresentation (K := K) Q e).evenCliffordEquivProdEnd
noncomputable def evenWittCliffordEquivProdMatrix [FiniteDimensional K V] (Q : QuadraticForm K V)
    (hQ : 0 < Q.wittIndex) (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    CliffordAlgebra.even Q ≃ₐ[K]
      Matrix (Fin (2 ^ (Module.finrank K V / 2 - 1)))
          (Fin (2 ^ (Module.finrank K V / 2 - 1))) K ×
        Matrix (Fin (2 ^ (Module.finrank K V / 2 - 1)))
          (Fin (2 ^ (Module.finrank K V / 2 - 1))) K := by
  let bW := Module.finBasis K Q.wittSubspace
  letI : FiniteDimensional K (WittExteriorModel (K := K) Q) :=
    bW.ExteriorAlgebra.finiteDimensional_of_finite
  let hEven : Module.finrank K (evenWittExterior (K := K) Q) =
      2 ^ (Module.finrank K V / 2 - 1) :=
    finrank_evenWittExterior_of_hyperbolic (K := K) Q hQ e
  let hOdd : Module.finrank K (oddWittExterior (K := K) Q) =
      2 ^ (Module.finrank K V / 2 - 1) :=
    finrank_oddWittExterior_of_hyperbolic (K := K) Q hQ e
  let bEven :
      Module.Basis (Fin (2 ^ (Module.finrank K V / 2 - 1))) K (evenWittExterior (K := K) Q) :=
    Module.finBasisOfFinrankEq K (evenWittExterior (K := K) Q) hEven
  let bOdd :
      Module.Basis (Fin (2 ^ (Module.finrank K V / 2 - 1))) K (oddWittExterior (K := K) Q) :=
    Module.finBasisOfFinrankEq K (oddWittExterior (K := K) Q) hOdd
  exact (evenWittCliffordEquivProdEnd (K := K) Q e).trans
    (AlgEquiv.prodCongr (LinearMap.toMatrixAlgEquiv bEven) (LinearMap.toMatrixAlgEquiv bOdd))
noncomputable def evenWittSpinRepresentation (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    spinGroup Q →* Module.End K (evenWittExterior (K := K) Q) :=
  HyperbolicPresentation.evenSpinRepresentation
    (K := K) (Q := Q) (wittPresentation (K := K) Q e)
noncomputable def oddWittSpinRepresentation (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    spinGroup Q →* Module.End K (oddWittExterior (K := K) Q) :=
  HyperbolicPresentation.oddSpinRepresentation
    (K := K) (Q := Q) (wittPresentation (K := K) Q e)
noncomputable def positiveWittSpinRepresentation (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    spinGroup Q →* Module.End K (positiveWittExterior (K := K) Q) :=
  HyperbolicPresentation.positiveChiralSpinRepresentation
    (K := K) (Q := Q) (wittPresentation (K := K) Q e)
noncomputable def negativeWittSpinRepresentation (Q : QuadraticForm K V)
    (e : Q.IsometryEquiv (QuadraticForm.dualProd K Q.wittSubspace)) :
    spinGroup Q →* Module.End K (negativeWittExterior (K := K) Q) :=
  HyperbolicPresentation.negativeChiralSpinRepresentation
    (K := K) (Q := Q) (wittPresentation (K := K) Q e)
noncomputable def splitWittPresentation (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    HyperbolicPresentation Q :=
  wittPresentation (K := K) Q (QuadraticForm.splitWittIsometryEquiv (K := K) Q hQ hsplit)
noncomputable def splitWittCliffordAction (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    CliffordAlgebra Q →ₐ[K] Module.End K (WittExteriorModel (K := K) Q) :=
  HyperbolicPresentation.cliffordAction
    (K := K) (Q := Q) (splitWittPresentation (K := K) Q hQ hsplit)
noncomputable abbrev splitWittCliffordModule (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    Module (CliffordAlgebra Q) (WittExteriorModel (K := K) Q) :=
  HyperbolicPresentation.cliffordModule
    (K := K) (Q := Q) (splitWittPresentation (K := K) Q hQ hsplit)
noncomputable def splitWittSpinRepresentation (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    spinGroup Q →* Module.End K (WittExteriorModel (K := K) Q) :=
  HyperbolicPresentation.spinRepresentation
    (K := K) (Q := Q) (splitWittPresentation (K := K) Q hQ hsplit)
noncomputable abbrev splitWittSpinMulAction (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    MulAction (spinGroup Q) (WittExteriorModel (K := K) Q) :=
  HyperbolicPresentation.spinMulAction
    (K := K) (Q := Q) (splitWittPresentation (K := K) Q hQ hsplit)
noncomputable def splitWittCliffordEquivEnd [FiniteDimensional K V] (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    CliffordAlgebra Q ≃ₐ[K] Module.End K (WittExteriorModel (K := K) Q) :=
  (splitWittPresentation (K := K) Q hQ hsplit).cliffordEquivEnd
noncomputable def splitWittCliffordEquivMatrix [FiniteDimensional K V] (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    CliffordAlgebra Q ≃ₐ[K]
      Matrix (Fin (2 ^ (Module.finrank K V / 2))) (Fin (2 ^ (Module.finrank K V / 2))) K :=
  let hdim : Module.finrank K (WittExteriorModel (K := K) Q) = 2 ^ (Module.finrank K V / 2) :=
    finrank_wittExteriorModel_of_hyperbolic (K := K) Q
      (QuadraticForm.splitWittIsometryEquiv (K := K) Q hQ hsplit)
  (splitWittPresentation (K := K) Q hQ hsplit).cliffordEquivMatrixOfFinrankEq hdim
noncomputable def evenSplitWittCliffordAction (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    CliffordAlgebra.even Q →ₐ[K] Module.End K (evenWittExterior (K := K) Q) :=
  HyperbolicPresentation.evenCliffordAction
    (K := K) (Q := Q) (P := splitWittPresentation (K := K) Q hQ hsplit)
noncomputable def oddSplitWittCliffordAction (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    CliffordAlgebra.even Q →ₐ[K] Module.End K (oddWittExterior (K := K) Q) :=
  HyperbolicPresentation.oddCliffordAction
    (K := K) (Q := Q) (P := splitWittPresentation (K := K) Q hQ hsplit)
noncomputable abbrev evenSplitWittCliffordModule (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    Module (CliffordAlgebra.even Q) (evenWittExterior (K := K) Q) :=
  HyperbolicPresentation.evenCliffordModule
    (K := K) (Q := Q) (P := splitWittPresentation (K := K) Q hQ hsplit)
noncomputable abbrev oddSplitWittCliffordModule (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    Module (CliffordAlgebra.even Q) (oddWittExterior (K := K) Q) :=
  HyperbolicPresentation.oddCliffordModule
    (K := K) (Q := Q) (P := splitWittPresentation (K := K) Q hQ hsplit)
noncomputable def positiveSplitWittCliffordAction (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    CliffordAlgebra.even Q →ₐ[K] Module.End K (positiveWittExterior (K := K) Q) :=
  HyperbolicPresentation.positiveChiralCliffordAction
    (K := K) (Q := Q) (splitWittPresentation (K := K) Q hQ hsplit)
noncomputable def negativeSplitWittCliffordAction (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    CliffordAlgebra.even Q →ₐ[K] Module.End K (negativeWittExterior (K := K) Q) :=
  HyperbolicPresentation.negativeChiralCliffordAction
    (K := K) (Q := Q) (splitWittPresentation (K := K) Q hQ hsplit)
noncomputable abbrev positiveSplitWittCliffordModule (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    Module (CliffordAlgebra.even Q) (positiveWittExterior (K := K) Q) :=
  HyperbolicPresentation.positiveChiralCliffordModule
    (K := K) (Q := Q) (splitWittPresentation (K := K) Q hQ hsplit)
noncomputable abbrev negativeSplitWittCliffordModule (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    Module (CliffordAlgebra.even Q) (negativeWittExterior (K := K) Q) :=
  HyperbolicPresentation.negativeChiralCliffordModule
    (K := K) (Q := Q) (splitWittPresentation (K := K) Q hQ hsplit)
noncomputable def evenSplitWittCliffordEquivProdEnd [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    CliffordAlgebra.even Q ≃ₐ[K]
      Module.End K (evenWittExterior (K := K) Q) ×
        Module.End K (oddWittExterior (K := K) Q) :=
  evenWittCliffordEquivProdEnd (K := K) Q
    (QuadraticForm.splitWittIsometryEquiv (K := K) Q hQ hsplit)
noncomputable def evenSplitWittCliffordEquivProdMatrix [FiniteDimensional K V]
    (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) (hW : 0 < Q.wittIndex) :
    CliffordAlgebra.even Q ≃ₐ[K]
      Matrix (Fin (2 ^ (Module.finrank K V / 2 - 1)))
          (Fin (2 ^ (Module.finrank K V / 2 - 1))) K ×
        Matrix (Fin (2 ^ (Module.finrank K V / 2 - 1)))
          (Fin (2 ^ (Module.finrank K V / 2 - 1))) K :=
  evenWittCliffordEquivProdMatrix (K := K) Q hW
    (QuadraticForm.splitWittIsometryEquiv (K := K) Q hQ hsplit)
noncomputable def evenSplitWittSpinRepresentation (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    spinGroup Q →* Module.End K (evenWittExterior (K := K) Q) :=
  HyperbolicPresentation.evenSpinRepresentation
    (K := K) (Q := Q) (splitWittPresentation (K := K) Q hQ hsplit)
noncomputable def oddSplitWittSpinRepresentation (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    spinGroup Q →* Module.End K (oddWittExterior (K := K) Q) :=
  HyperbolicPresentation.oddSpinRepresentation
    (K := K) (Q := Q) (splitWittPresentation (K := K) Q hQ hsplit)
noncomputable def positiveSplitWittSpinRepresentation (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    spinGroup Q →* Module.End K (positiveWittExterior (K := K) Q) :=
  HyperbolicPresentation.positiveChiralSpinRepresentation
    (K := K) (Q := Q) (splitWittPresentation (K := K) Q hQ hsplit)
noncomputable def negativeSplitWittSpinRepresentation (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    spinGroup Q →* Module.End K (negativeWittExterior (K := K) Q) :=
  HyperbolicPresentation.negativeChiralSpinRepresentation
    (K := K) (Q := Q) (splitWittPresentation (K := K) Q hQ hsplit)
abbrev splitSpinorModule (Q : QuadraticForm K V) :=
  WittExteriorModel (K := K) Q
noncomputable abbrev positiveHalfSpinorModule (Q : QuadraticForm K V) :=
  positiveWittExterior (K := K) Q
noncomputable abbrev negativeHalfSpinorModule (Q : QuadraticForm K V) :=
  negativeWittExterior (K := K) Q
noncomputable def splitSpinorCliffordAction (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    CliffordAlgebra Q →ₐ[K] Module.End K (splitSpinorModule (K := K) Q) :=
  splitWittCliffordAction (K := K) Q hQ hsplit
noncomputable abbrev splitSpinorCliffordModule (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    Module (CliffordAlgebra Q) (splitSpinorModule (K := K) Q) :=
  splitWittCliffordModule (K := K) Q hQ hsplit
noncomputable def positiveHalfSpinorCliffordAction (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    CliffordAlgebra.even Q →ₐ[K] Module.End K (positiveHalfSpinorModule (K := K) Q) :=
  positiveSplitWittCliffordAction (K := K) Q hQ hsplit
noncomputable def negativeHalfSpinorCliffordAction (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    CliffordAlgebra.even Q →ₐ[K] Module.End K (negativeHalfSpinorModule (K := K) Q) :=
  negativeSplitWittCliffordAction (K := K) Q hQ hsplit
noncomputable abbrev positiveHalfSpinorCliffordModule (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    Module (CliffordAlgebra.even Q) (positiveHalfSpinorModule (K := K) Q) :=
  positiveSplitWittCliffordModule (K := K) Q hQ hsplit
noncomputable abbrev negativeHalfSpinorCliffordModule (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    Module (CliffordAlgebra.even Q) (negativeHalfSpinorModule (K := K) Q) :=
  negativeSplitWittCliffordModule (K := K) Q hQ hsplit
noncomputable def splitSpinorRepresentation (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    spinGroup Q →* Module.End K (splitSpinorModule (K := K) Q) :=
  splitWittSpinRepresentation (K := K) Q hQ hsplit
noncomputable def positiveHalfSpinRepresentation (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    spinGroup Q →* Module.End K (positiveHalfSpinorModule (K := K) Q) :=
  positiveSplitWittSpinRepresentation (K := K) Q hQ hsplit
noncomputable def negativeHalfSpinRepresentation (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex) :
    spinGroup Q →* Module.End K (negativeHalfSpinorModule (K := K) Q) :=
  negativeSplitWittSpinRepresentation (K := K) Q hQ hsplit
noncomputable def splitSpinorSubmoduleImageAction (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (g : MonoidHom.range (spinIsometryRepresentation (Q := Q)))
    (L : Submodule K (splitSpinorModule (K := K) Q)) :
    Submodule K (splitSpinorModule (K := K) Q) :=
  (splitWittPresentation (K := K) Q hQ hsplit).spinIsometryImageSubmoduleAction g L
noncomputable def positiveHalfSpinorSubmoduleImageAction (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (g : MonoidHom.range (spinIsometryRepresentation (Q := Q)))
    (L : Submodule K (positiveHalfSpinorModule (K := K) Q)) :
    Submodule K (positiveHalfSpinorModule (K := K) Q) :=
  (splitWittPresentation (K := K) Q hQ hsplit).positiveChiralSpinIsometryImageSubmoduleAction g L
noncomputable def negativeHalfSpinorSubmoduleImageAction (Q : QuadraticForm K V)
    (hQ : Q.Nondegenerate) (hsplit : Module.finrank K V = 2 * Q.wittIndex)
    (g : MonoidHom.range (spinIsometryRepresentation (Q := Q)))
    (L : Submodule K (negativeHalfSpinorModule (K := K) Q)) :
    Submodule K (negativeHalfSpinorModule (K := K) Q) :=
  (splitWittPresentation (K := K) Q hQ hsplit).negativeChiralSpinIsometryImageSubmoduleAction g L
theorem positiveHalfSpinorModule_eq_evenWittExterior (Q : QuadraticForm K V) :
    positiveHalfSpinorModule (K := K) Q = evenWittExterior (K := K) Q :=
  positiveWittExterior_eq_evenWittExterior Q
theorem negativeHalfSpinorModule_eq_oddWittExterior (Q : QuadraticForm K V) :
    negativeHalfSpinorModule (K := K) Q = oddWittExterior (K := K) Q :=
  negativeWittExterior_eq_oddWittExterior Q
noncomputable def positiveHalfSpinorModuleLinearEquivEvenWittExterior (Q : QuadraticForm K V) :
    positiveHalfSpinorModule (K := K) Q ≃ₗ[K] evenWittExterior (K := K) Q :=
  LinearEquiv.ofEq _ _ (positiveHalfSpinorModule_eq_evenWittExterior (K := K) Q)
noncomputable def negativeHalfSpinorModuleLinearEquivOddWittExterior (Q : QuadraticForm K V) :
    negativeHalfSpinorModule (K := K) Q ≃ₗ[K] oddWittExterior (K := K) Q :=
  LinearEquiv.ofEq _ _ (negativeHalfSpinorModule_eq_oddWittExterior (K := K) Q)
end InvertibleTwo
end CanonicalWittPresentation
end Spinor


