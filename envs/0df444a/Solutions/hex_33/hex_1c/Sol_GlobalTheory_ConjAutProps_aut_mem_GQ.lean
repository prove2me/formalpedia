-- Prove2me | solution 1 for GlobalTheory.ConjAutProps.aut_mem_GQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:21:04.230131+00:00
-- url     : https://prove2.me/submissions/db4ce9bd-4892-4d74-b799-7f279e193e55

import Mathlib
import Definitions.hex_55.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SymplecticTensorMeasures
import Definitions.hex_df.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegralTransport
import Definitions.hex_e4.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousConjA
import Theorems.hex_d4.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_cA_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures (cE cE_cE cA_inc cA_cA ConjIsom conj_map_mem_unitaryGroup)
open GlobalTheory.LocWCompare
open scoped TensorProduct
open GlobalTheory GlobalTheory.ConjAutProps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
namespace GlobalTheory.ConjAutProps
theorem _root_.solution (s : ConjIsom V) {k : GA D V} (hk : k ∈ GQ V) : s.aut k ∈ GQ V := by
  obtain ⟨γ, hγ, e⟩ : ∃ γ ∈ Formalism.UG.UJ (cE D) V.gram, Formalism.UG.bc (incA D) γ = matHom V k := hk
  refine ⟨_, conj_map_mem_unitaryGroup (cE D) V.gram s.P γ s.iso hγ, ?_⟩
  change Formalism.UG.bc (incA D) (s.P * Matrix.GeneralLinearGroup.map (cE D) γ * s.P⁻¹) = matHom V (s.aut k)
  have h1 : Formalism.UG.bc (incA D) s.P = s.PA := Units.ext rfl
  have h2 : Formalism.UG.bc (incA D) (Matrix.GeneralLinearGroup.map (cE D) γ) = cG D _ (Formalism.UG.bc (incA D) γ) := by
    ext i j; exact (cA_inc _).symm
  rw [matHom_aut, map_mul, map_mul, map_inv, h1, h2, e]
end GlobalTheory.ConjAutProps
