-- Prove2me | solution 1 for Formalism.L2.Ker.jet_in_weight_space_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:59:34.363517+00:00
-- url     : https://prove2.me/submissions/32d6bd38-d7e0-4708-88f9-9522c797a43d

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Theorems.hex_14.hex_fb.Thm_Formalism_L2_Ker_lamTrue_natW
import Theorems.hex_22.hex_17.Thm_Formalism_L2_Ker_jet_in_vv_of_weight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Host Formalism.FrobeniusOrbits
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
namespace Formalism.L2.Ker
theorem _root_.solution (u : Pr.Word) {i : ℕ} (hi : i < R.m) : JetInVVStep W u i (W.lamTrue u (i + 1)) :=
  jet_in_vv_of_weight X.K X.Tau (R.N i) (R.N (i + 1)) (by unfold Ranks.N; rw [Nat.succ_mul]; omega) _ _ _ (lamTrue_natW W u hi)
end Formalism.L2.Ker
