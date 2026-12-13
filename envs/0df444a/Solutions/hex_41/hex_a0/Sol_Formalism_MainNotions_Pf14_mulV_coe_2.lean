-- Prove2me | solution 2 for Formalism.MainNotions.Pf14.mulV_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:34:07.336993+00:00
-- url     : https://prove2.me/submissions/c4c42935-985f-4e29-9cb4-38a445e92945

import Mathlib
import Definitions.hex_fe.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ScaleNegMono
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_2b.hex_3e.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeLatticeMulOfWeightSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
theorem solution {Kf : Type*} [Field Kf] {n' m : ℕ} {lam mu nu : Fin n' → Fin (m + 1) → ℤ}
    (hnu : nu = lam + mu) (h1 : IsDominant lam) (h2 : IsDominant mu) (x : Vsp Kf lam) (y : Vsp Kf mu) :
    ((mulV hnu h1 h2 x y : Vsp Kf nu) : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) = x * y := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold MvPolynomial; first | rfl | simp_all | ring | omega | grind | aesop)
