-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NuGalSquare.commute_phi_galBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:40:03.295999+00:00
-- url     : https://prove2.me/submissions/9ae48f4c-1cfc-44fc-9da7-27f26225ebcb

import Mathlib
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_3f.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuGaloisCompat
import Theorems.hex_7c.hex_17.Thm_CrystallineSemistableComparison_PAlg_galBase_cris
import Theorems.hex_8b.hex_ab.Thm_CrystallineSemistableComparison_PAlg_isBase_base
import Theorems.hex_c7.hex_1d.Thm_CrystallineSemistableComparison_PAlg_phi_cris
import Theorems.hex_25.hex_db.Thm_CrystallineSemistableComparison_RL_base_acr
import Theorems.hex_ea.hex_fd.Thm_GlobalTheory_CompanionTheory_TensOne_isBase_base
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_e5.hex_35.Thm_GroundTheory_PAdicHodge_ACris_phi_gal_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NuGalSquare
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace GlobalTheory.CompanionTheory.NuGalSquare
theorem _root_.solution (σ : Gal(PadicAlgCl l/K)) (n : ℕ) : Commute ((base l).phi n) (galBase σ n) :=
  RingHom.ext fun r => by
    obtain ⟨a, rfl⟩ := (RL.base_acr (base l) isBase_base).2 n |>.1 r
    change (base l).phi n (galBase σ n ((base l).cris n a)) = galBase σ n ((base l).phi n ((base l).cris n a))
    rw [galBase_cris, (base l).phi_cris, (base l).phi_cris, galBase_cris]
    exact congrArg _ (ACris.phi_gal_smul σ a)
end GlobalTheory.CompanionTheory.NuGalSquare
