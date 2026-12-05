-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevRead.hasRes_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:22:46.610059+00:00
-- url     : https://prove2.me/submissions/eac7d73e-9963-4432-b57b-f49be87e59c2

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_b0.hex_8b.Thm_GlobalTheory_Mem_Col2_LevRead_hasRes_add
import Theorems.hex_c5.hex_47.Thm_GlobalTheory_Mem_Col2_LevRead_hasRes_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevRead
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
theorem solution {ι : Type} (s : Finset ι) {z : ι → P.adicCompletion E} {c : ι → 𝓞 E ⧸ P.asIdeal}
    (h : ∀ i, HasRes P (z i) (c i)) : HasRes P (∑ i ∈ s, z i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasRes_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hasRes_add (h a) ih
