-- Prove2me | solution 1 for GlobalTheory.PolFan.eval_restr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:57:33.091095+00:00
-- url     : https://prove2.me/submissions/32e6fd7a-3809-4883-99f5-96913eb72582

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Theorems.hex_b8.hex_17.Thm_GlobalTheory_LocM_InvFun_eval_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef
open GlobalTheory GlobalTheory.PolFan
variable (O : Type) [CommRing O] [Module.Finite ℤ O]
variable {O} {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
namespace GlobalTheory.PolFan
theorem _root_.solution [Module.Finite ℤ X] (φ : InvFun ℤ) (B : X → X → ℝ) : (restr O φ).eval X B = φ.eval X B := by
  obtain ⟨n, r, hr⟩ := Module.Finite.exists_fin' O X
  rw [(restr O φ).eval_eq hr]
  exact φ.eval_comp (r := r.restrictScalars ℤ) hr B
end GlobalTheory.PolFan
