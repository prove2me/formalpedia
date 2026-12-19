-- Prove2me | Definitions.hex_95.hex_0a.Def_CVQKD_Parallel_SourceReplacement_Regrouping
-- name    : CVQKD_Parallel_SourceReplacement_Regrouping
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:22.392159+00:00
-- url     : https://prove2.me/theorems/950a94d0-aa59-5832-8951-4f38dff864a9
-- title:
--   CVQKD definitions for Parallel / SourceReplacement / Regrouping
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.SourceReplacement.Regrouping` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Full occupation regrouping and the action of an arbitrary bounded block map on the transmitted subsystem. No finite occupation projection is used. Specifically, it provides `abEveSplit`, `abEveSplit_apply`, `abModeEquiv`, `abOccupationPair`, `splitIndex` (5 declarations in total).
--
--   Mathematically, these definitions belong to the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.SourceReplacement.Regrouping` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/SourceReplacement/Regrouping.lean#L15-L129

import Definitions.hex_b2.hex_02.Def_CVQKD_Components_OpticalRegrouping
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Mathlib.Analysis.Normed.Lp.lpHolder

/-! Full occupation regrouping and the action of an arbitrary bounded block map
on the transmitted subsystem. No finite occupation projection is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.Components CVQKD.TraceClass

def abModeEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ ABModes n where
  toFun := Sum.elim (fun r => (r,0)) (fun r => (r,1))
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv p := by cases p <;> simp
  right_inv p := by rcases p with ⟨r,i⟩; fin_cases i <;> simp

/-- Alice is species 0 and the transmitted/Bob system is species 1. -/
def abOccupationPair (n : ℕ) :
    Occupation (Fin n) × Occupation (Fin n) ≃ Occupation (ABModes n) :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm.trans (Finsupp.equivCongrLeft (abModeEquiv n))

section Eve
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

 def splitIndex (n : ℕ) (κ : Type*) :
    Occupation (Fin n) × (Occupation (Fin n) × κ) ≃ Occupation (ABModes n) × κ where
  toFun p := (abOccupationPair n (p.1,p.2.1),p.2.2)
  invFun p := ((abOccupationPair n).symm p.1 |>.1, ((abOccupationPair n).symm p.1 |>.2,p.2))
  left_inv p := by simp
  right_inv p := by simp

/-- Full associativity/regrouping with arbitrary retained Hilbert-space Eve. -/
def abEveSplit (n : ℕ) : EveSpace (Occupation (ABModes n)) E ≃ₗᵢ[ℂ]
    EveSpace (Occupation (Fin n)) (EveSpace (Occupation (Fin n)) E) :=
  (eveBasis (chosenBasis E)).repr.trans
    ((occupationReindex (splitIndex n (basisIndex E))).trans
      (eveBasis (eveBasis (chosenBasis E))).repr.symm)

@[simp] theorem abEveSplit_apply (n : ℕ) (ψ : EveSpace (Occupation (ABModes n)) E)
    (a b : Occupation (Fin n)) :
    abEveSplit n ψ a b = ψ (abOccupationPair n (a,b)) := by
  apply (chosenBasis E).repr.injective
  ext k
  have h := congrArg (fun w : lp
      (fun _ : Occupation (Fin n) × (Occupation (Fin n) × basisIndex E) => ℂ) 2 => w (a,(b,k)))
    ((eveBasis (eveBasis (chosenBasis E))).repr.apply_symm_apply
      (occupationReindex (splitIndex n (basisIndex E)) ((eveBasis (chosenBasis E)).repr ψ)))
  simp only [eveBasis_repr, occupationReindex_apply, eveBasis_apply, lp.inner_single_left] at h
  change inner ℂ ((chosenBasis E) k) (abEveSplit n ψ a b) =
    (eveBasis (chosenBasis E)).repr ψ (abOccupationPair n (a,b),k) at h
  rw [eveBasis_repr] at h
  simpa only [HilbertBasis.repr_apply_apply] using h

end Eve

end CVQKD.Parallel.SourceReplacement


