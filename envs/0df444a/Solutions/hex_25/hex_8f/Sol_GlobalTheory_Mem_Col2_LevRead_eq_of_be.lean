-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevRead.eq_of_be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:15.198021+00:00
-- url     : https://prove2.me/submissions/da0f0b06-7761-4be3-b921-d662b0e7e11e

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single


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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] {hc : CMData F E} {n : ℕ}
  {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.Mem.Col2.LevRead
theorem _root_.solution (p : DecoF E n ST SG Q) (w : SG) {A B : Matrix (Fin n) (Fin n) (𝓞 E ⧸ w.1.asIdeal)}
    (h : ∀ v ∈ p.deco.1.N, A *ᵥ p.deco.1.be w v = B *ᵥ p.deco.1.be w v) : A = B := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  obtain ⟨v, hv, e⟩ := p.deco.2.be_surj w (Pi.single j 1)
  rw [← e]
  exact h v hv
end GlobalTheory.Mem.Col2.LevRead
