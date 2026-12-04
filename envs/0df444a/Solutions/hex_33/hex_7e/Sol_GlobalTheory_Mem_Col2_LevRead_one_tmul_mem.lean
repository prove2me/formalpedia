-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevRead.one_tmul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:19.174493+00:00
-- url     : https://prove2.me/submissions/b671cc6d-3ceb-4d1c-b0ed-2b58d8b4bfd6

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
namespace GlobalTheory.Mem.Col2.LevRead
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {a : v.adicCompletion F} (ha : a ∈ v.adicCompletionIntegers F) :
    (1 : E) ⊗ₜ[F] a ∈ intV E v :=
  Subring.subset_closure (Or.inr ⟨⟨a, ha⟩, rfl⟩)
end GlobalTheory.Mem.Col2.LevRead
