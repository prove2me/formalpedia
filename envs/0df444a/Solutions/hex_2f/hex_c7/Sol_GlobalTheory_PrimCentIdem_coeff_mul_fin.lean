-- Prove2me | solution 1 for GlobalTheory.PrimCentIdem.coeff_mul_fin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:33:56.681323+00:00
-- url     : https://prove2.me/submissions/31857e30-91b7-4bac-a898-e520f6df257b

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_e1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentsSimpleFDRepFiniteFinsumEqOne
import Definitions.hex_38.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SimpleRepCentralIdempotentIsCentralIdempotent
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimitiveCentralIdempotentEqSimpleRepIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
noncomputable section
open GlobalTheory GlobalTheory.PrimCentIdem
open CategoryTheory
variable {Γ : Type} [Group Γ] [Fintype Γ]
theorem solution (a b : MonoidAlgebra ℂ Γ) (x : Γ) :
    (a * b).coeff x = ∑ q, a.coeff q * b.coeff (q⁻¹ * x) := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
  intro q; simp
