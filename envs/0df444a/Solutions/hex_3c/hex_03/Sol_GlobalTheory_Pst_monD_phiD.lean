-- Prove2me | solution 1 for GlobalTheory.Pst.monD_phiD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:02:28.432171+00:00
-- url     : https://prove2.me/submissions/99adad07-2dfe-4326-9d31-7b990d9f4656

import Mathlib
import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
import Theorems.hex_e0.hex_d9.Thm_GlobalTheory_Pst_monV_phiV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
  (LL : Type) [Field LL] [Algebra ℚ_[l] LL]
  (V : Type) [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
variable {LL V}
variable {K : FinExt l} (ρ : Representation LL ↥(GK K) V)
namespace GlobalTheory.Pst
theorem _root_.solution : monD P ρ * phiD P ρ = (l : LL) • (phiD P ρ * monD P ρ) :=
  LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (monV_phiV P) x.1)
end GlobalTheory.Pst
