-- Prove2me | solution 1 for UpperTheory.V.Fr.NRep.map_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:35:25.029354+00:00
-- url     : https://prove2.me/submissions/6f897b4d-129f-4173-9d39-089bb1141694

import Definitions.hex_85.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ContinuousCoboundaries2
import Definitions.hex_d9.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_LeAdicClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3
open UpperTheory UpperTheory.V UpperTheory.V.Fr
variable {l : ℕ} [Fact l.Prime] {k : Type} [Field k] (F : Frame l k) (n : ℕ)
open UpperTheory.V.Fr.NRep
variable {F n} {K K' : Type} [CommRing K] [CommRing K']
namespace UpperTheory.V.Fr.NRep
theorem _root_.solution {K'' : Type} [CommRing K''] (f : K →+* K') (f' : K' →+* K'') (ρ : NRep F n K) :
    (ρ.map f).map f' = ρ.map (f'.comp f) := rfl
end UpperTheory.V.Fr.NRep
