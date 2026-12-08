-- Prove2me | solution 3 for UpperTheory.V.Fr.NRep.map_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:54:20.329236+00:00
-- url     : https://prove2.me/submissions/da5a7b3f-6dc8-4358-80c9-53a19fa97df7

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
theorem solution {K'' : Type} [CommRing K''] (f : K →+* K') (f' : K' →+* K'') (ρ : NRep F n K) :
    (ρ.map f).map f' = ρ.map (f'.comp f) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold map; try unfold f'.comp; first | rfl | ring | abel | norm_num | simp_all | grind)
