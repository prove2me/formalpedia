-- Prove2me | Definitions.hex_dc.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsTransportGL
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:45:11.31892+00:00
-- url     : https://prove2.me/theorems/dc8e7f75-8071-5b27-ab9d-e1c1d13e0366
-- title:
--   Invariant Sections Transport GL
-- statement:
--   Definitions and structural lemmas for Invariant Sections Transport GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/InvariantSectionsTransportGL.lean

import Definitions.hex_26.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial
section Pos
variable {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] {m : ℕ}
def fuT (γ : GL (Fin (m + 1)) Kf) (lam : Fin (m + 1) → ℤ) (F : MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf) :
    MvPolynomial (Fin (m + 1) × Fin (m + 1)) Kf :=
  ((γ : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf).det ^ (-(lam (Fin.last m)))) •
    rowAct Kf ((γ⁻¹ : GL (Fin (m + 1)) Kf) : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) F
end Pos
section Tw
variable {W Qq O Kf : Type} [CommRing W] [Field Qq] [Algebra W Qq] [CommRing O] [Field Kf] [Algebra O Kf] {k : ℕ}
def fuF (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (s : ℕ) : Qq →+* Kf := ι.comp ((σ ^ s : Qq ≃+* Qq) : Qq →+* Qq)
def fuG (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (s : ℕ) (g : GL (Fin k) Qq) : GL (Fin k) Kf :=
  Matrix.GeneralLinearGroup.map (fuF ι σ s) g
end Tw
section Ten
variable {Kf : Type} [Field Kf] {n' m : ℕ}
def fuTT (lam0 : Fin n' → Fin (m + 1) → ℤ) (γ : Fin n' → GL (Fin (m + 1)) Kf) :
    MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf →ₗ[Kf]
      MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf :=
  (∏ s, ((γ s : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf).det ^ (-(lamAt lam0 s (Fin.last m))))) •
    (blockAct Kf (n := m + 1) fun s => (((γ s)⁻¹ : GL (Fin (m + 1)) Kf) : Matrix (Fin (m + 1)) (Fin (m + 1)) Kf)).toLinearMap
end Ten
end Formalism.MainNotions.flipOneThree.Pf
end


