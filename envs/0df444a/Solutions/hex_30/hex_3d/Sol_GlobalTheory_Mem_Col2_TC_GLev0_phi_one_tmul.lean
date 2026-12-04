-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.GLev0.phi_one_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:12:10.845578+00:00
-- url     : https://prove2.me/submissions/5d978d2a-b347-4d75-a86b-8df51fcae77a

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
namespace GlobalTheory.Mem.Col2.TC.GLev0
theorem _root_.solution {σ : B.host.E →ₐ[B.host.F] B.host.E} (G : GLoc B.host.F B.host.E σ B.host.g) (i : Fin 2)
    (v : HeightOneSpectrum (𝓞 B.host.F)) (h : (B.host.g i : 𝓞 B.host.F) ∈ v.asIdeal) (a : v.adicCompletion B.host.F) :
    G.phi i v h ((1 : B.host.E) ⊗ₜ[B.host.F] a) = a := by
  show (G.sp i v h _).1 = a
  rw [G.sp_alg]
end GlobalTheory.Mem.Col2.TC.GLev0
