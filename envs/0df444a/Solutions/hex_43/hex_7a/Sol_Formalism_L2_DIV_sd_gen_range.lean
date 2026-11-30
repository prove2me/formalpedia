-- Prove2me | solution 1 for Formalism.L2.DIV.sd_gen_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:57:49.14808+00:00
-- url     : https://prove2.me/submissions/07e83b85-4656-4502-9c1c-c14f31b6c272

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c4.hex_0d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaRoundFreeHolds
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
omit [NumberField K]
namespace Formalism.L2.DIV
theorem _root_.solution {κ : ι → Type} (f : ∀ τ : ι, κ τ → MvPolynomial (Fin n × Fin n) K) :
    nbGen (fun τ => Set.range (f τ)) = Set.range fun i : (∀ τ, κ τ) => ten fun τ => f τ (i τ) := by
  ext P
  constructor
  · rintro ⟨g, hg, rfl⟩
    choose i hi using hg
    exact ⟨i, congrArg ten (funext hi)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, fun τ => ⟨i τ, rfl⟩, rfl⟩
end Formalism.L2.DIV
