-- Prove2me | solution 1 for Formalism.L2.KerInert.Ent.ent_of_K1gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:21:28.546166+00:00
-- url     : https://prove2.me/submissions/85cbe3bf-ec49-4011-9a1a-a9c84f536a66

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_55.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestEntOf
import Definitions.hex_ce.hex_1c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleThirdOfSecondEleventh
import Theorems.hex_77.hex_09.Thm_Formalism_L2_KerInert_Ent_geZ_iff
import Theorems.hex_a5.hex_c5.Thm_Formalism_L2_KerInert_Ent_geP_applyD_prod_FC_mul
import Theorems.hex_a1.hex_ee.Thm_Formalism_L2_KerInert_Ent_first_kernel_product_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.L2.PairingIndexBounds.PowerSeriesNecessity Finset
attribute [local instance] Formalism.L2.G.Pend.wittFractionAlgebraCp
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Ent
variable {p : ℕ} [Fact p.Prime]
variable (X : Sys p) (be : MvPowerSeries (Fin 2) (K0 p))
namespace Formalism.L2.KerInert.Ent
theorem _root_.solution (j : ℕ) (hLow : ∀ v, LowZC X be j v) {Th : MvPowerSeries (X.EA j ⊕ X.EA j) ℂ_[p]}
    (hK : ExtensionGeneratorCondition p ℂ_[p] (Formalism.L2.G.Pend.OcC p) be Th) (I : X.ColCh j) (n : X.FrI j →₀ ℕ) :
    GeZ (MvPolynomial.coeff n (applyD (X.PI j I fun _ => 0) (X.ThZA ℂ_[p] j Th))) := by
  obtain ⟨U1, hU1, rfl⟩ := first_kernel_product_factor X be j hK
  exact (geZ_iff _).2 (geP_applyD_prod_FC_mul X be j hLow U1 hU1 I n)
end Formalism.L2.KerInert.Ent
