-- Prove2me | Definitions.hex_bf.hex_c3.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideLat
-- name    : Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideLat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:23:42.296531+00:00
-- url     : https://prove2.me/theorems/bfc3027d-5306-5cfc-83c9-7a3fbea9ae06
-- title:
--   Test Side Lat
-- statement:
--   Definitions and structural lemmas for Test Side Lat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/TestSideLat.lean

import Definitions.hex_3b.hex_8a.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideTen
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
structure PosCore (O Kf : Type) [CommRing O] [Field Kf] [Algebra O Kf] (p m : ℕ) (lam : Fin (m + 1) → ℤ) (N : ℕ)
    (β : ↥(dualWeyl Kf (m + 1) (m + 1) (nuOf lam)) ≃ₗ[Kf]
      Module.Dual Kf ↥(dualWeyl Kf (m + 1) (m + 1) (nuOf lam))) : Prop where
  up : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf, IsUnit M.det →
    ∀ Q : ↥(dualWeyl Kf (m + 1) (m + 1) (nuOf lam)),
      (∀ P : ↥(dualWeyl Kf (m + 1) (m + 1) (nuOf lam)),
        (P : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf) ∈ nablaLTw O Kf m lam M →
          β Q P ∈ Set.range (algebraMap O Kf)) →
      (Q : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf) ∈ nablaLTw O Kf m lam (M⁻¹).transpose
  low : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf, IsUnit M.det →
    ∀ Q P : ↥(dualWeyl Kf (m + 1) (m + 1) (nuOf lam)),
      (Q : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf) ∈ nablaLTw O Kf m lam (M⁻¹).transpose →
      (P : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf) ∈ nablaLTw O Kf m lam M →
        β (((p : Kf) ^ N) • Q) P ∈ Set.range (algebraMap O Kf)
end Formalism.L2.G.Model


