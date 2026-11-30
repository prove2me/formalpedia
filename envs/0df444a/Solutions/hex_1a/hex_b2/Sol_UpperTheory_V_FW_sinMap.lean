-- Prove2me | solution 1 for UpperTheory.V.FW.sinMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:17:42.34128+00:00
-- url     : https://prove2.me/submissions/ee881f9e-f1f0-47ba-8319-2ed7c3475a11

import Definitions.hex_61.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_TwSingle
import Definitions.hex_80.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_SinMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.FW
namespace UpperTheory.V.FW
theorem _root_.solution :
    ∀ (k A B ι : Type) [CommRing k] [AddCommGroup A] [AddCommGroup B] [Fintype ι] [DecidableEq ι] (φ : A →+ B) (η : ι → A) (N : ℕ) (P : ℕ → k), AddMonoidAlgebra.mapDomainRingHom k φ (sinE η N P) = sinE (fun i => φ (η i)) N P := by
  intro k A B ι _ _ _ _ _ φ η N P
  unfold sinE
  simp only [map_sum, map_mul, map_prod, map_sub, map_one, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, map_nsmul]
end UpperTheory.V.FW
