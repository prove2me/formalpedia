-- Prove2me | solution 1 for KStar.TotallyRealRoots.mem_twistInvOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:35:50.002661+00:00
-- url     : https://prove2.me/submissions/3edc8560-62f6-4c6b-b9cc-db9c31663385

import Definitions.hex_92.hex_b1.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_FinrankAdjoinRootsEqRootDeg
import Definitions.hex_11.hex_ee.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAbelian
import Definitions.hex_b5.hex_5b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_SumArith
import Definitions.hex_6d.hex_7f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_Generate
import Definitions.hex_cb.hex_5e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_EqOneOfMemPrincOne
import Definitions.hex_ee.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_CostCond
import Definitions.hex_9f.hex_dc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_LengthFrac
import Definitions.hex_80.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_RestrictScalarsTwistInvOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.TotallyRealRoots
open IsDiscreteValuationRing
variable (l : ℕ) [Fact l.Prime] (O : Type*) [CommRing O] [Algebra ℤ_[l] O]
variable {l O}
namespace KStar.TotallyRealRoots
theorem _root_.solution {A : Type*} [AddCommGroup A] [Module O A] {U : Subgroup ℤ_[l]ˣ} {tr : ℕ}
    {x : A} : x ∈ twistInvOver l O A U tr ↔
      ∀ u ∈ U, (algebraMap ℤ_[l] O (u : ℤ_[l]) ^ tr) • x = x := Iff.rfl
end KStar.TotallyRealRoots
