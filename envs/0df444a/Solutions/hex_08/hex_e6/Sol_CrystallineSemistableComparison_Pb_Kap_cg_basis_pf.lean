-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.cg_basis_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:43:20.094054+00:00
-- url     : https://prove2.me/submissions/624af4c2-bcf5-450b-9903-a3ee7e3ae96b

import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_df.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BcOnFalse
import Definitions.hex_5e.hex_1b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_CgBasis
import Theorems.hex_3f.hex_1a.Thm_CrystallineSemistableComparison_Pb_Kap_cg_basis_pdP
import Theorems.hex_66.hex_b1.Thm_CrystallineSemistableComparison_Pb_Kap_cg_basis_empty
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_34.hex_12.Thm_CrystallineSemistableComparison_Pb_basisB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K} {m : ℕ}
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution {L : Lev R m} (hL : L.Good) (M : Model l K) (hM : M.Sm) (s : ℕ) (U : Cov M.q) (hU : ∀ α, U.d α + m ≤ s)
    (j : ℕ) {a : ℕ} (bs : Module.Basis (Fin a) K (HdR M.q j)) (w : HO (QB L M s) j) :
    ∃! g : Fin a → L.B, w = ∑ t, g t • muB L.γB M.q 1 s {⊤} j (bs t) := by
  rcases isEmpty_or_nonempty U.ι with h0 | h1
  · exact cg_basis_empty hL M hM s U h0 j bs w
  · obtain ⟨α⟩ := h1
    have hms : m ≤ s := le_trans (Nat.le_add_left _ _) (hU α)
    exact (basisB L.γB s m (cg_basis_pdP hL) hms M.q U hU {⊤} sSup_singleton j bs).1 w
end CrystallineSemistableComparison.Pb.Kap
