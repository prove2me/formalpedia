-- Prove2me | Definitions.hex_02.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_MemHomogeneousExponentsOneBlock
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_MemHomogeneousExponentsOneBlock
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:07:48.472614+00:00
-- url     : https://prove2.me/theorems/02294e49-9ac5-5729-a562-f456b384f22f
-- title:
--   Mem Homogeneous Exponents One Block
-- statement:
--   Definitions and structural lemmas for Mem Homogeneous Exponents One Block, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeightTraceProducts/MemHomogeneousExponentsOneBlock.lean

import Definitions.hex_9d.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_ThFacts
import Definitions.hex_bb.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_CoeffScale
import Definitions.hex_f2.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_FinMH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace UpperTheory.V.Z.Sym.Wt
variable {K : Type} [Fintype K] {d : ℕ}
def glue (μ : K → (Unit × Fin d →₀ ℕ)) : K × Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p => μ p.1 ((), p.2)
def inB (k : K) (p : Unit × Fin d) : K × Fin d := (k, p.2)
def deg1 (d n : ℕ) : Finset (Unit × Fin d →₀ ℕ) := Finset.finsuppAntidiag Finset.univ n
end UpperTheory.V.Z.Sym.Wt
end


