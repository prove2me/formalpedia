-- Prove2me | Definitions.hex_da.hex_6f.Def_CVQKD_Components_FiniteCopyCoherent
-- name    : CVQKD_Components_FiniteCopyCoherent
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:59.592041+00:00
-- url     : https://prove2.me/theorems/da6f7806-96e8-517b-aca3-19a185de8792
-- title:
--   CVQKD definitions for Components / FiniteCopyCoherent
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.FiniteCopyCoherent` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The literal physical coherent vector and actual honest/Eve component have finite products of their one-copy occupation coefficients. Specifically, it provides `firstPhysicalOccupation`, `firstPhysicalOccupation_inl`, `firstPhysicalOccupation_inr`, `physicalOccupationCopies_first`, `physicalOccupationCopies_one`, `physicalOccupationCopies_second`, `secondPhysicalOccupation`, `secondPhysicalOccupation_inl`, `secondPhysicalOccupation_inr` (9 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.FiniteCopyCoherent` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/FiniteCopyCoherent.lean#L12-L85

import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_45.hex_90.Def_CVQKD_Fock_CopyTensor
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

/-! The literal physical coherent vector and actual honest/Eve component
have finite products of their one-copy occupation coefficients. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder TensorProduct
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

def firstPhysicalOccupation (n m : ℕ) (d : Occupation (PhysicalModes (n + m))) :
    Occupation (PhysicalModes n) :=
  (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (splitModes n m) d)).1

def secondPhysicalOccupation (n m : ℕ) (d : Occupation (PhysicalModes (n + m))) :
    Occupation (PhysicalModes m) :=
  (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (splitModes n m) d)).2

theorem firstPhysicalOccupation_inl (n m : ℕ) (d : Occupation (PhysicalModes (n + m)))
    (i : Fin n) (j : Fin 2) :
    firstPhysicalOccupation n m d (Sum.inl (i,j)) = d (Sum.inl (Fin.castAdd m i,j)) := by
  simp only [firstPhysicalOccupation, Finsupp.fst_sumFinsuppEquivProdFinsupp,
    Finsupp.equivMapDomain_apply]
  rw [← splitModes_left_first n m i j, Equiv.symm_apply_apply]

theorem firstPhysicalOccupation_inr (n m : ℕ) (d : Occupation (PhysicalModes (n + m)))
    (i : Fin n) (j : Fin 2) :
    firstPhysicalOccupation n m d (Sum.inr (i,j)) = d (Sum.inr (Fin.castAdd m i,j)) := by
  simp only [firstPhysicalOccupation, Finsupp.fst_sumFinsuppEquivProdFinsupp,
    Finsupp.equivMapDomain_apply]
  rw [← splitModes_right_first n m i j, Equiv.symm_apply_apply]

theorem secondPhysicalOccupation_inl (n m : ℕ) (d : Occupation (PhysicalModes (n + m)))
    (i : Fin m) (j : Fin 2) :
    secondPhysicalOccupation n m d (Sum.inl (i,j)) = d (Sum.inl (Fin.natAdd n i,j)) := by
  simp only [secondPhysicalOccupation, Finsupp.snd_sumFinsuppEquivProdFinsupp,
    Finsupp.equivMapDomain_apply]
  rw [← splitModes_left_second n m i j, Equiv.symm_apply_apply]

theorem secondPhysicalOccupation_inr (n m : ℕ) (d : Occupation (PhysicalModes (n + m)))
    (i : Fin m) (j : Fin 2) :
    secondPhysicalOccupation n m d (Sum.inr (i,j)) = d (Sum.inr (Fin.natAdd n i,j)) := by
  simp only [secondPhysicalOccupation, Finsupp.snd_sumFinsuppEquivProdFinsupp,
    Finsupp.equivMapDomain_apply]
  rw [← splitModes_right_second n m i j, Equiv.symm_apply_apply]

theorem physicalOccupationCopies_first (n m : ℕ) (d : Occupation (PhysicalModes (n + m)))
    (i : Fin n) :
    physicalOccupationCopies n (firstPhysicalOccupation n m d) i =
      physicalOccupationCopies (n + m) d (Fin.castAdd m i) := by
  ext a
  rcases a with ⟨r,j⟩ | ⟨r,j⟩ <;>
    simp only [physicalOccupationCopies_apply, embedPhysicalCopyMode, Sum.map_inl, Sum.map_inr,
      firstPhysicalOccupation_inl, firstPhysicalOccupation_inr]

theorem physicalOccupationCopies_second (n m : ℕ) (d : Occupation (PhysicalModes (n + m)))
    (i : Fin m) :
    physicalOccupationCopies m (secondPhysicalOccupation n m d) i =
      physicalOccupationCopies (n + m) d (Fin.natAdd n i) := by
  ext a
  rcases a with ⟨r,j⟩ | ⟨r,j⟩ <;>
    simp only [physicalOccupationCopies_apply, embedPhysicalCopyMode, Sum.map_inl, Sum.map_inr,
      secondPhysicalOccupation_inl, secondPhysicalOccupation_inr]

@[simp] theorem physicalOccupationCopies_one (d : Occupation (PhysicalModes 1)) (i : Fin 1) :
    physicalOccupationCopies 1 d i = d := by
  ext a
  rcases a with ⟨r,j⟩ | ⟨r,j⟩ <;>
    have hr : r = i := Subsingleton.elim _ _ <;> subst r <;> rfl

end CVQKD.Components


