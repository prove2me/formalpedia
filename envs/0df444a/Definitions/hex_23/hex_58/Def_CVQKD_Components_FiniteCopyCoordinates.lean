-- Prove2me | Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
-- name    : CVQKD_Components_FiniteCopyCoordinates
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:33.347709+00:00
-- url     : https://prove2.me/theorems/2358b542-c02f-505a-9f6b-b52ad257f382
-- title:
--   CVQKD definitions for Components / FiniteCopyCoordinates
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.FiniteCopyCoordinates` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Complete copy-coordinate bijections, retaining honest and Eve registers. No photon cutoff or tensor-category construction is involved. Specifically, it provides `copyOccupationCopies`, `copyOccupationCopies_apply`, `copyOccupationCopies_pair`, `copyProduct`, `copyProduct_apply`, `copyProduct_inner`, `copyProduct_norm_sq`, `embedPhysicalCopyMode`, `outcomeOccupationCopies`, `outcomeOccupationCopies_apply`, and 5 further auxiliary declarations (15 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.FiniteCopyCoordinates` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/FiniteCopyCoordinates.lean#L14-L98

import Definitions.hex_17.hex_3b.Def_CVQKD_Components_FiniteCopyBobTensor
import Definitions.hex_20.hex_18.Def_CVQKD_Components_OneCopyTensor
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_7d.hex_b5.Def_CVQKD_Fock_FiniteOccupationProduct
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Complete copy-coordinate bijections, retaining honest and Eve registers.
No photon cutoff or tensor-category construction is involved. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

def copyOccupationCopies (n : ℕ) : Occupation (ABModes n) ≃ (Fin n → Occupation (ABModes 1)) where
  toFun d i := Finsupp.equivFunOnFinite.symm (fun a => d (i,a.2))
  invFun k := Finsupp.equivFunOnFinite.symm (fun a => k a.1 (0,a.2))
  left_inv d := by ext a; simp
  right_inv k := by
    funext i
    ext ⟨r,j⟩
    have hr : r = 0 := Subsingleton.elim _ _
    subst r
    simp

@[simp] theorem copyOccupationCopies_apply (n : ℕ) (d : Occupation (ABModes n))
    (i : Fin n) (r : Fin 1) (j : Fin 2) : copyOccupationCopies n d i (r,j) = d (i,j) := rfl

def outcomeOccupationCopies (n : ℕ) : Occupation (Fin n) ≃ (Fin n → Occupation (Fin 1)) where
  toFun d i := Finsupp.equivFunOnFinite.symm (fun _ => d i)
  invFun k := Finsupp.equivFunOnFinite.symm (fun i => k i 0)
  left_inv d := by ext i; simp
  right_inv k := by
    funext i
    apply Finsupp.ext
    intro r
    have hr : r = 0 := Subsingleton.elim _ _
    subst r
    simp

@[simp] theorem outcomeOccupationCopies_apply (n : ℕ) (d : Occupation (Fin n))
    (i : Fin n) (r : Fin 1) : outcomeOccupationCopies n d i r = d i := rfl

def embedPhysicalCopyMode (n : ℕ) (i : Fin n) : PhysicalModes 1 → PhysicalModes n :=
  Sum.map (fun a => (i,a.2)) (fun a => (i,a.2))

def physicalOccupationCopies (n : ℕ) : Occupation (PhysicalModes n) ≃
    (Fin n → Occupation (PhysicalModes 1)) where
  toFun d i := Finsupp.equivFunOnFinite.symm (fun a => d (embedPhysicalCopyMode n i a))
  invFun k := Finsupp.equivFunOnFinite.symm (Sum.elim
    (fun a => k a.1 (Sum.inl (0,a.2))) (fun a => k a.1 (Sum.inr (0,a.2))))
  left_inv d := by ext a; cases a <;> simp [embedPhysicalCopyMode]
  right_inv k := by
    funext i
    ext a
    rcases a with ⟨r,j⟩ | ⟨r,j⟩ <;>
      have hr : r = 0 := Subsingleton.elim _ _ <;> subst r <;>
      simp [embedPhysicalCopyMode]

@[simp] theorem physicalOccupationCopies_apply (n : ℕ) (d : Occupation (PhysicalModes n))
    (i : Fin n) (a : PhysicalModes 1) :
    physicalOccupationCopies n d i a = d (embedPhysicalCopyMode n i a) := rfl

theorem physicalOccupationCopies_paired (n : ℕ) (d e : Occupation (ABModes n)) (i : Fin n) :
    physicalOccupationCopies n (pairedOccupation n d e) i =
      pairedOccupation 1 (copyOccupationCopies n d i) (copyOccupationCopies n e i) := by
  ext a
  rcases a with ⟨r,j⟩ | ⟨r,j⟩ <;> fin_cases j <;>
    simp [physicalOccupationCopies_apply, pairedOccupation, Finsupp.equivMapDomain_apply,
      CVQKD.Invariant.regroupABCopy, embedPhysicalCopyMode]

theorem copyOccupationCopies_pair (n : ℕ) (a b : Occupation (Fin n)) (i : Fin n) :
    copyOccupationCopies n (finiteCopyOccupationPair n (a,b)) i =
      oneCopyOccupationPair (outcomeOccupationCopies n a i, outcomeOccupationCopies n b i) := by
  ext ⟨r,j⟩
  fin_cases j <;>
    simp [copyOccupationCopies_apply, finiteCopyOccupationPair, oneCopyOccupationPair,
      Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply,
      finiteCopyModeEquiv, oneCopyModeEquiv]

def copyProduct (n : ℕ) (v : Fin n → CanonicalCopy 1) : CanonicalCopy n :=
  occupationReindex (copyOccupationCopies n) (finiteOccupationProduct n v)

@[simp] theorem copyProduct_apply (n : ℕ) (v : Fin n → CanonicalCopy 1)
    (d : Occupation (ABModes n)) : copyProduct n v d = ∏ i, v i (copyOccupationCopies n d i) := rfl

theorem copyProduct_inner (n : ℕ) (v w : Fin n → CanonicalCopy 1) :
    inner ℂ (copyProduct n v) (copyProduct n w) = ∏ i, inner ℂ (v i) (w i) := by
  rw [copyProduct, copyProduct, (occupationReindex (copyOccupationCopies n)).inner_map_map,
    finiteOccupationProduct_inner]

theorem copyProduct_norm_sq (n : ℕ) (v : Fin n → CanonicalCopy 1) :
    ‖copyProduct n v‖ ^ 2 = ∏ i, ‖v i‖ ^ 2 := by
  rw [copyProduct, LinearIsometryEquiv.norm_map, finiteOccupationProduct_norm_sq]

def recordCopy (n : ℕ) (y : Outcome n) (i : Fin n) : Outcome 1 := WithLp.toLp 2 (fun _ => y i)

@[simp] theorem recordCopy_apply (n : ℕ) (y : Outcome n) (i : Fin n) (r : Fin 1) :
    recordCopy n y i r = y i := rfl

end CVQKD.Components


