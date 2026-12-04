-- Prove2me | solution 1 for Formalism.L2.Ker.exists_tabNe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:33:53.489633+00:00
-- url     : https://prove2.me/submissions/aa216f4d-4eb5-434a-b84e-d3ddf56f99f6

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Theorems.hex_06.hex_2b.Thm_Formalism_L2_Ker_exists_jetMap_ne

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
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}
namespace Formalism.L2.Ker
theorem _root_.solution (hab : a ≤ b) (lam : ι → DomWeight a) (n : ι → ℕ) (hV : DIV.VV K lam ≠ ⊥) :
    ∃ J : (DVar ι a b →₀ ℕ) → K, TabNe lam n J := by
  obtain ⟨P, hP, hP0⟩ := (Submodule.ne_bot_iff _).1 hV
  obtain ⟨J, hJ⟩ := exists_jetMap_ne hab n P hP0
  exact ⟨J, P, hP, hJ⟩
end Formalism.L2.Ker
