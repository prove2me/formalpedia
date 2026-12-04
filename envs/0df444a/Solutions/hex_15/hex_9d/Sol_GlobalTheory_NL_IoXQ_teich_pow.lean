-- Prove2me | solution 1 for GlobalTheory.NL.IoXQ.teich_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:02.035284+00:00
-- url     : https://prove2.me/submissions/af9d0e2b-9e3b-49af-b62c-3b11924aae8a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Theorems.hex_c1.hex_92.Thm_P2M_GlobalTheory_NL_IoXQ__root_pow_56dec73660ab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.IoXQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL PowerSeries
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {LL : FinExt l}
  {W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))} {s : ℕ}
  (E : EtTie W (RA LL) (RW LL) (inclR LL) (φRW LL) (fun g : ↥(GK K) => AI.gRW LL (g : GQ l))
    ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] (WittVector.teichmuller l (AI.εroot s) - 1)))
omit E
namespace GlobalTheory.NL.IoXQ
theorem _root_.solution (hs : W.s = s) : WittVector.teichmuller l (AI.εroot s) ^ ((P.PD K).p ^ (W.s - 1)) =
    WittVector.teichmuller l AI.ε1 := by
  obtain ⟨k, hk⟩ : ∃ k, s = k + 1 := ⟨s - 1, by have := W.s_pos; omega⟩
  rw [← map_pow, P.PD_p K, hs, hk, Nat.add_sub_cancel, εroot_pow]
end GlobalTheory.NL.IoXQ
