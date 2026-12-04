-- Prove2me | solution 1 for Formalism.L2.Ker.jetOp_sum
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T15:18:55.581193+00:00
-- url     : https://prove2.me/submissions/902f99c4-c1b1-4dbc-9f56-c834da72233e

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}
theorem solution {κ : Type} (s : Finset κ) (lam : ι → DomWeight a) (lam' : ι → DomWeight b) (J : κ → (DVar ι a b →₀ ℕ) → K)
    (n : ι → ℕ) : jetOp lam lam' (fun m => ∑ i ∈ s, J i m) n = ∑ i ∈ s, jetOp lam lam' (J i) n := by
  classical
  have hL : jetLin (ι := ι) (a := a) (b := b) (fun m => ∑ i ∈ s, J i m) = ∑ i ∈ s, jetLin (J i) := by
    apply (basisMonomials _ K).ext
    intro m
    simp only [jetLin, Module.Basis.constr_basis, LinearMap.sum_apply]
    rw [map_sum]
  apply LinearMap.ext
  intro P
  simp only [jetOp, jetMap, LinearMap.comp_apply, hL, LinearMap.sum_apply, map_sum]
