-- Prove2me | solution 1 for UpperTheory.KStar.Cyc.fix_of_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:34:41.967179+00:00
-- url     : https://prove2.me/submissions/b8faeaf7-f467-46e0-b045-a969f487f368

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
import Definitions.hex_ec.hex_f4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FiniteDimensionalRoots
import Theorems.hex_c2.hex_24.Thm_Formalism_HC_HostRaw_image_mem_of_roots


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open UpperTheory UpperTheory.KStar UpperTheory.KStar.Cyc
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.KStar.Cyc
theorem _root_.solution {φ : Formalism.HC.Frame} (H : Formalism.HC.HostRaw φ) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (J : H.E →+* Ω)
    (σ : Ω →+* Ω) (h : ∀ t : Ω, t ^ H.condN = 1 → σ t = t) (x : H.E) : σ (J x) = J x :=
  H.image_mem_of_roots J (RingHom.eqLocusField σ (RingHom.id Ω)) h x
end UpperTheory.KStar.Cyc
