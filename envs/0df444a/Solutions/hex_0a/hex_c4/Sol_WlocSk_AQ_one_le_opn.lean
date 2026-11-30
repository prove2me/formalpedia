-- Prove2me | solution 1 for WlocSk.AQ.one_le_opn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:41:29.846876+00:00
-- url     : https://prove2.me/submissions/b0144b35-9d80-49ca-baa3-4c32fa6c8a57

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Definitions.hex_56.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2OfHypotheses
import Theorems.hex_9d.hex_d4.Thm_WlocSk_AQ_opn_nonneg
import Theorems.hex_67.hex_f9.Thm_WlocSk_AQ_opn_mul
import Theorems.hex_db.hex_12.Thm_WlocSk_AQ_opn_conjTranspose
import Theorems.hex_51.hex_79.Thm_WlocSk_AQ_opn_one
import Theorems.hex_95.hex_56.Thm_Formalism_FourierDecayAlt_P_B2x2_inv_eq
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e9.hex_e6.Thm_WlocSk_Grp_inv_eq
import Theorems.hex_cc.hex_77.Thm_WlocSk_Grp_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal Classical
open WlocSk
open WlocSk.AQ
variable {k r : ℕ}
attribute [local instance] WlocSk.AQ.instAlgCLM
attribute [local instance] WlocSk.AQ.instModCLM
namespace WlocSk.AQ
theorem _root_.solution {g : Mat k r} (hg : g ∈ Gr k r) : 1 ≤ opn (Formalism.QuantumDeterminants.Hpk k r) * opn g := by
  have h1 : opn (1 : Mat k r) ≤ opn g⁻¹ * opn g := by rw [← Grp.inv_mul hg]; exact opn_mul _ _
  have h2 : opn g⁻¹ ≤ opn (Formalism.QuantumDeterminants.Hpk k r) * opn g * opn (Formalism.QuantumDeterminants.Hpk k r) := by
    rw [Grp.inv_eq hg]
    calc opn (Formalism.QuantumDeterminants.Hpk k r * gᴴ * Formalism.QuantumDeterminants.Hpk k r)
        ≤ opn (Formalism.QuantumDeterminants.Hpk k r * gᴴ) * opn (Formalism.QuantumDeterminants.Hpk k r) := opn_mul _ _
      _ ≤ opn (Formalism.QuantumDeterminants.Hpk k r) * opn gᴴ * opn (Formalism.QuantumDeterminants.Hpk k r) :=
          mul_le_mul_of_nonneg_right (opn_mul _ _) (opn_nonneg _)
      _ = _ := by rw [opn_conjTranspose]
  rw [opn_one] at h1
  have h0 := opn_nonneg g
  have hH := opn_nonneg (Formalism.QuantumDeterminants.Hpk k r)
  have h3 : 1 ≤ (opn (Formalism.QuantumDeterminants.Hpk k r) * opn g) ^ 2 := by nlinarith
  by_contra hlt
  push_neg at hlt
  have := pow_lt_one₀ (mul_nonneg hH h0) hlt two_ne_zero
  linarith
end WlocSk.AQ
